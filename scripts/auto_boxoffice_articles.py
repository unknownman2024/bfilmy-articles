#!/usr/bin/env python3
"""
BFILMY Automated Box Office Article Generator (Google News Ready)
-----------------------------------------------------------------
Reads real-time India Live Box Office & Advance Bookings data from
bfilmyapi.pages.dev (with archive fallback on bfilmyapi{YEAR}.pages.dev),
merges format/language variants via mergedmovies.json, enriches top films
from bfilmyimages.pages.dev metadata, and writes factual, Google News-grade
articles matching the exact schema of {YEAR}/{slug}.json and articles/latest.json.

Zero external dependencies (Python 3.10+ stdlib only).
Zero secrets required.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import html
import json
import os
import re
import sys
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone
from typing import Any, Dict, List, Optional, Tuple

IST = timezone(timedelta(hours=5, minutes=30))
SITE_ORIGIN = "https://bfilmy.pages.dev"
ARTICLE_ORIGIN = "https://bfilmyarticles.pages.dev"
DEFAULT_BANNER = f"{SITE_ORIGIN}/banner.jpg"
IMAGE_META_BASE = "https://bfilmyimages.pages.dev/database"
MERGED_MOVIES_URL = f"{SITE_ORIGIN}/mergedmovies.json"
MOVIE_OVERRIDES_URL = f"{SITE_ORIGIN}/movieoverrides.json"
LOCAL_OVERRIDES_PATH = "movieoverrides.json"
LATEST_INDEX_PATH = os.path.join("articles", "latest.json")

MIN_ROUNDUP_GROSS = 500_000.0        # ₹5 Lakh
MIN_SPOTLIGHT_GROSS = 10_000_000.0   # ₹1.00 Crore
MIN_SPOTLIGHT_SOLD = 25_000
MAX_SPOTLIGHTS_PER_DAY = 2
MIN_ADVANCE_GROSS = 5_000_000.0      # ₹50 Lakh
MIN_ADVANCE_SOLD = 15_000
MIN_UPCOMING_ADV_GROSS = 10_000_000.0  # ₹1.00 Crore
MIN_UPCOMING_ADV_SOLD = 25_000
MAX_UPCOMING_SPOTLIGHTS = 2
UPCOMING_SCAN_DAYS = 5

CHAIN_ALIASES = {
    "pvr": "PVR",
    "inox": "INOX",
    "cinepolis": "Cinepolis",
    "pvr inox": "PVR INOX",
    "miraj": "Miraj",
    "movie time": "MovieTime",
    "movietime": "MovieTime",
    "rajhans": "Rajhans",
    "mukta a2": "Mukta A2",
    "wave": "Wave",
    "carnival": "Carnival",
    "asian": "Asian",
    "ags": "AGS",
    "sathyam": "Sathyam",
}


def fetch_json(url: str, timeout: int = 12) -> Optional[Any]:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "BFILMY-AutoDesk/1.0 (+https://bfilmy.pages.dev)",
            "Accept": "application/json",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if resp.status != 200:
                return None
            raw = resp.read().decode("utf-8", errors="replace")
            return json.loads(raw)
    except (urllib.error.URLError, urllib.error.HTTPError, json.JSONDecodeError, TimeoutError, ValueError):
        return None


def slugify(text: str) -> str:
    s = str(text or "").lower().strip()
    s = s.replace("&", " and ")
    s = re.sub(r"[^a-z0-9]+", "-", s)
    s = re.sub(r"-{2,}", "-", s).strip("-")
    return s or "untitled"


def fmt_inr_short(amount: float) -> str:
    val = float(amount or 0)
    if val >= 1e7:
        return f"₹{val / 1e7:.2f} Crore"
    if val >= 1e5:
        return f"₹{val / 1e5:.2f} Lakh"
    return f"₹{val:,.0f}"


def fmt_int(num: int) -> str:
    return f"{int(round(num or 0)):,}"


def fmt_date_long(d: date) -> str:
    return f"{d.strftime('%B')} {d.day}, {d.year}"


def fmt_date_slug(d: date) -> str:
    return f"{d.day}-{d.strftime('%B').lower()}-{d.year}"


def fmt_ist_label(dt: datetime) -> str:
    h = dt.strftime("%I").lstrip("0") or "12"
    return f"{fmt_date_long(dt.date())} • {h}:{dt.strftime('%M %p')} IST"


def esc(val: Any) -> str:
    return html.escape(str(val if val is not None else ""), quote=True)


_ROMAN_TOKENS = {"i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x"}


def normalize_movie_text(name: str) -> str:
    s = re.sub(r"\[[^\]]*\]", " ", str(name or ""))
    s = re.sub(r"\([^)]*\)", " ", s)
    s = s.lower().replace("&", " and ")
    s = re.sub(r"[^a-z0-9\s]+", " ", s)
    return re.sub(r"\s+", " ", s).strip()


def normalize_alias_key(name: str) -> str:
    return normalize_movie_text(name).replace(" ", "")


def movie_digits_key(name: str) -> str:
    return "-".join(re.findall(r"\d+", normalize_movie_text(name)))


def normalize_iso_date(raw: Any) -> Optional[str]:
    if raw is None or raw == "":
        return None
    s = str(raw).strip()
    m = re.match(r"^(\d{4})[-/](\d{1,2})[-/](\d{1,2})", s)
    if m:
        y, mo, da = int(m.group(1)), int(m.group(2)), int(m.group(3))
        try:
            return date(y, mo, da).isoformat()
        except ValueError:
            return None
    digits = re.sub(r"[^0-9]", "", s)
    if len(digits) == 8:
        try:
            return date(int(digits[:4]), int(digits[4:6]), int(digits[6:8])).isoformat()
        except ValueError:
            return None
    return None


def is_safe_fuzzy_match(raw_a: str, raw_b: str) -> bool:
    """Safe fuzzy matcher protecting sequel numbers (War vs War 2, Dune 2 vs Dune 3) and Roman numerals."""
    na = normalize_movie_text(raw_a)
    nb = normalize_movie_text(raw_b)
    if not na or not nb:
        return False
    if na == nb:
        return True
    a = na.replace(" ", "")
    b = nb.replace(" ", "")
    if not a or not b:
        return False
    if a == b:
        return True
    if movie_digits_key(na) != movie_digits_key(nb):
        return False
    ta = na.split(" ")
    tb = nb.split(" ")
    if ta[-1] != tb[-1] and ta[-1] in _ROMAN_TOKENS and tb[-1] in _ROMAN_TOKENS:
        return False
    la, lb = len(a), len(b)
    min_len = min(la, lb)
    if min_len < 5:
        return False
    # Exact 1-edit match (with doubled-letter safety at len 5)
    if abs(la - lb) == 0:
        mismatches = sum(1 for x, y in zip(a, b) if x != y)
        if mismatches == 1:
            return True
    elif abs(la - lb) == 1:
        shorter, longer = (a, b) if la < lb else (b, a)
        i = j = 0
        skipped = False
        skip_idx = -1
        while i < len(shorter) and j < len(longer):
            if shorter[i] == longer[j]:
                i += 1
                j += 1
            elif not skipped:
                skipped = True
                skip_idx = j
                j += 1
            else:
                skipped = False
                break
        if skipped or (i == len(shorter) and j == len(longer)):
            if not skipped:
                skip_idx = len(longer) - 1
            if min_len == 5:
                ch = longer[skip_idx]
                return (skip_idx > 0 and longer[skip_idx - 1] == ch) or (
                    skip_idx + 1 < len(longer) and longer[skip_idx + 1] == ch
                )
            return True
    # High-confidence SequenceMatcher for longer titles (typos/spacing/subtitles)
    if min_len >= 7:
        ratio = difflib.SequenceMatcher(None, a, b).ratio()
        if ratio >= 0.89:
            return True
        if min_len >= 12 and ta[0] == tb[0] and ratio >= 0.85:
            return True
    return False


class MergeIndex:
    """Unified mergedmovies.json index supporting legacy arrays, flat strings, and rich override objects."""

    def __init__(self) -> None:
        self.by_norm: Dict[str, str] = {}
        self.by_compact: Dict[str, str] = {}
        self.by_slug: Dict[str, str] = {}
        self.aliases_by_canon: Dict[str, List[str]] = {}
        self.overrides_by_canon: Dict[str, Dict[str, Any]] = {}

    def _ensure_override(self, canon: str) -> Dict[str, Any]:
        ov = self.overrides_by_canon.get(canon)
        if ov is None:
            ov = {"name": canon, "aliases": [canon], "releaseDate": None, "premiereDate": None}
            self.overrides_by_canon[canon] = ov
        return ov

    def register(self, alias: str, canon: str) -> None:
        c = str(canon or "").strip()
        a = str(alias or "").strip()
        if not c or not a:
            return
        na = normalize_movie_text(a)
        ca = na.replace(" ", "")
        sa = slugify(a)
        if na:
            self.by_norm[na] = c
        if ca:
            self.by_compact[ca] = c
        if sa:
            self.by_slug[sa] = c
        al_list = self.aliases_by_canon.setdefault(c, [])
        if a not in al_list:
            al_list.append(a)
        if c not in al_list:
            al_list.append(c)
        ov = self._ensure_override(c)
        if a not in ov["aliases"]:
            ov["aliases"].append(a)
        if c not in ov["aliases"]:
            ov["aliases"].append(c)

    def resolve_canon(self, raw_title: str) -> Optional[str]:
        t = str(raw_title or "").strip()
        if not t:
            return None
        na = normalize_movie_text(t)
        ca = na.replace(" ", "")
        sa = slugify(t)
        hit = self.by_norm.get(na) or self.by_compact.get(ca) or self.by_slug.get(sa)
        if hit:
            return hit
        # Safe fuzzy fallback against registered mergedmovies.json entries
        for canon, aliases in self.aliases_by_canon.items():
            for alias in aliases:
                if is_safe_fuzzy_match(t, alias):
                    return canon
        return None

    def get_override(self, raw_title: str) -> Optional[Dict[str, Any]]:
        canon = self.resolve_canon(raw_title)
        if not canon:
            return None
        return self.overrides_by_canon.get(canon)

    def get(self, key: str, default: str = "") -> str:
        """Dict-compatible helper for existing callers."""
        return self.resolve_canon(key) or default


def build_merge_lookup(merged_map: Any) -> MergeIndex:
    idx = MergeIndex()
    if not isinstance(merged_map, dict):
        return idx
    for key, val in merged_map.items():
        clean_key = str(key or "").strip()
        if not clean_key:
            continue
        if isinstance(val, list):
            # Legacy schema: { "Canonical Name": ["Alias 1", "Alias 2"] }
            idx.register(clean_key, clean_key)
            for alias in val:
                if isinstance(alias, str) and alias.strip():
                    idx.register(alias, clean_key)
        elif isinstance(val, str) and val.strip():
            # Flat fallback schema: { "Alias": "Canonical Name" }
            idx.register(clean_key, val.strip())
        elif isinstance(val, dict):
            # Rich override schema: { "Key": { "name"?, "aliases"?, "releaseDate"?, "premiereDate"? } }
            raw_name = val.get("name")
            canon = raw_name.strip() if isinstance(raw_name, str) and raw_name.strip() else clean_key
            idx.register(clean_key, canon)
            idx.register(canon, canon)
            aliases = val.get("aliases")
            if isinstance(aliases, list):
                for alias in aliases:
                    if isinstance(alias, str) and alias.strip():
                        idx.register(alias, canon)
            ov = idx._ensure_override(canon)
            rel = normalize_iso_date(val.get("releaseDate") or val.get("release_date"))
            prem = normalize_iso_date(
                val.get("premiereDate")
                or val.get("premiere_date")
                or val.get("premieres")
                or val.get("premiere")
            )
            if rel:
                ov["releaseDate"] = rel
            if prem:
                ov["premiereDate"] = prem
    return idx


def merge_movie_overrides(idx: MergeIndex, overrides_map: Any) -> MergeIndex:
    """Apply separate movieoverrides.json entries onto MergeIndex (overrides > mergedmovies > metadata)."""
    if not isinstance(overrides_map, dict):
        return idx
    for key, val in overrides_map.items():
        clean_key = str(key or "").strip()
        if not clean_key or not isinstance(val, dict):
            continue
        raw_name = val.get("name")
        canon = raw_name.strip() if isinstance(raw_name, str) and raw_name.strip() else clean_key
        idx.register(clean_key, canon)
        idx.register(canon, canon)
        aliases = val.get("aliases")
        if isinstance(aliases, list):
            for alias in aliases:
                if isinstance(alias, str) and alias.strip():
                    idx.register(alias, canon)
        ov = idx._ensure_override(canon)
        rel = normalize_iso_date(val.get("releaseDate") or val.get("release_date"))
        prem = normalize_iso_date(
            val.get("premiereDate")
            or val.get("premiere_date")
            or val.get("premieres")
            or val.get("premiere")
        )
        if rel:
            ov["releaseDate"] = rel
        if prem:
            ov["premiereDate"] = prem
    return idx


def resolve_effective_movie_meta(
    raw_name: str,
    api_meta: Optional[Dict[str, Any]],
    merge_index: MergeIndex,
) -> Dict[str, Any]:
    """Enforces strict precedence: mergedmovies.json > metadata.json for name, releaseDate, premiereDate."""
    merged_meta: Dict[str, Any] = dict(api_meta) if isinstance(api_meta, dict) else {}
    ov = merge_index.get_override(raw_name)
    if not ov and merged_meta.get("name"):
        ov = merge_index.get_override(str(merged_meta["name"]))

    api_name = str(merged_meta.get("name") or "").strip() or None
    api_rel = normalize_iso_date(merged_meta.get("releaseDate"))
    api_prem = normalize_iso_date(
        merged_meta.get("premiereDate") or merged_meta.get("premieres") or merged_meta.get("premiere")
    )

    eff_name = (ov["name"] if ov and ov.get("name") else None) or api_name or raw_name
    eff_rel = (ov["releaseDate"] if ov and ov.get("releaseDate") else None) or api_rel
    eff_prem = (ov["premiereDate"] if ov and ov.get("premiereDate") else None) or api_prem

    merged_meta["name"] = eff_name
    if eff_rel:
        merged_meta["releaseDate"] = eff_rel
    if eff_prem:
        merged_meta["premiereDate"] = eff_prem
    merged_meta["_overrideSource"] = {
        "name": "merged" if (ov and ov.get("name")) else ("metadata" if api_name else "raw"),
        "releaseDate": "merged" if (ov and ov.get("releaseDate")) else ("metadata" if api_rel else "none"),
        "premiereDate": "merged" if (ov and ov.get("premiereDate")) else ("metadata" if api_prem else "none"),
        "aliases": list(ov["aliases"]) if ov else [],
    }
    return merged_meta


def parse_movie_key(raw_key: str) -> Tuple[str, str, str]:
    # Format: "Movie Name [3D | Hindi]"
    m = re.match(r"^(.*?)\s*\[(.*?)\]\s*$", str(raw_key or "").strip())
    if not m:
        return str(raw_key or "").strip(), "2D", "Unknown"
    base = m.group(1).strip()
    inside = m.group(2)
    parts = [p.strip() for p in inside.split("|") if p.strip()]
    fmt = parts[0] if len(parts) >= 1 else "2D"
    lang = parts[1] if len(parts) >= 2 else "Unknown"
    return base, fmt, lang


def normalize_chain_name(raw_chain: str) -> str:
    s = str(raw_chain or "").strip()
    if not s:
        return "Independent"
    low = s.lower()
    for key, label in CHAIN_ALIASES.items():
        if key in low:
            return label
    return s


def load_summary_for_date(folder: str, target_date: date, today_ist: date) -> Tuple[Optional[Dict[str, Any]], str]:
    compact = target_date.strftime("%Y%m%d")
    year = target_date.year
    api_year = max(2025, year)
    md = target_date.strftime("%m-%d")
    age_days = (today_ist - target_date).days
    archive_url = f"https://bfilmyapi{api_year}.pages.dev/{folder}/data/{year}/{md}_finalsummary.json"
    live_url = f"https://bfilmyapi.pages.dev/{folder}/data/{compact}/finalsummary.json"
    urls = [archive_url, live_url] if (age_days >= 2 or year <= 2025) else [live_url, archive_url]
    for url in urls:
        data = fetch_json(url, timeout=12)
        if isinstance(data, dict) and isinstance(data.get("movies"), dict) and len(data["movies"]) > 0:
            return data, url
    return None, urls[0]


def aggregate_movies(summary: Dict[str, Any], merge_lookup: MergeIndex) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    raw_movies = summary.get("movies") or {}
    grouped: Dict[str, Dict[str, Any]] = {}
    all_states: Dict[str, Dict[str, float]] = {}
    all_chains: Dict[str, Dict[str, float]] = {}
    totals = {
        "gross": 0.0,
        "sold": 0,
        "totalSeats": 0,
        "shows": 0,
        "fastfilling": 0,
        "housefull": 0,
    }

    for raw_key, entry in raw_movies.items():
        if not isinstance(entry, dict):
            continue
        base, fmt, lang = parse_movie_key(raw_key)
        canon = merge_lookup.resolve_canon(base) or base
        if not canon:
            continue

        gross = float(entry.get("gross") or 0)
        sold = int(entry.get("sold") or 0)
        seats = int(entry.get("totalSeats") or 0)
        shows = int(entry.get("shows") or 0)
        venues = int(entry.get("venues") or 0)
        cities = int(entry.get("cities") or 0)
        ff = int(entry.get("fastfilling") or 0)
        hf = int(entry.get("housefull") or 0)

        totals["gross"] += gross
        totals["sold"] += sold
        totals["totalSeats"] += seats
        totals["shows"] += shows
        totals["fastfilling"] += ff
        totals["housefull"] += hf

        if canon not in grouped:
            grouped[canon] = {
                "name": canon,
                "slug": slugify(canon),
                "gross": 0.0,
                "sold": 0,
                "totalSeats": 0,
                "shows": 0,
                "venuesMax": 0,
                "citiesMax": 0,
                "fastfilling": 0,
                "housefull": 0,
                "languages": {},
                "formats": {},
                "states": {},
                "chains": {},
                "cities": {},
            }
        rec = grouped[canon]
        rec["gross"] += gross
        rec["sold"] += sold
        rec["totalSeats"] += seats
        rec["shows"] += shows
        rec["venuesMax"] = max(rec["venuesMax"], venues)
        rec["citiesMax"] = max(rec["citiesMax"], cities)
        rec["fastfilling"] += ff
        rec["housefull"] += hf

        lang_bucket = rec["languages"].setdefault(lang, {"gross": 0.0, "sold": 0, "shows": 0, "totalSeats": 0})
        lang_bucket["gross"] += gross
        lang_bucket["sold"] += sold
        lang_bucket["shows"] += shows
        lang_bucket["totalSeats"] += seats

        fmt_bucket = rec["formats"].setdefault(fmt, {"gross": 0.0, "sold": 0, "shows": 0})
        fmt_bucket["gross"] += gross
        fmt_bucket["sold"] += sold
        fmt_bucket["shows"] += shows

        for det in (entry.get("details") or []):
            if not isinstance(det, dict):
                continue
            st = str(det.get("state") or "").strip() or "Other"
            ct = str(det.get("city") or "").strip()
            dg = float(det.get("gross") or 0)
            ds = int(det.get("sold") or 0)
            dsh = int(det.get("shows") or 0)
            dse = int(det.get("totalSeats") or 0)

            sb = rec["states"].setdefault(st, {"gross": 0.0, "sold": 0, "shows": 0, "totalSeats": 0})
            sb["gross"] += dg
            sb["sold"] += ds
            sb["shows"] += dsh
            sb["totalSeats"] += dse

            gsb = all_states.setdefault(st, {"gross": 0.0, "sold": 0.0, "shows": 0.0})
            gsb["gross"] += dg
            gsb["sold"] += ds
            gsb["shows"] += dsh

            if ct:
                cb = rec["cities"].setdefault(ct, {"gross": 0.0, "sold": 0, "shows": 0, "totalSeats": 0, "state": st})
                cb["gross"] += dg
                cb["sold"] += ds
                cb["shows"] += dsh
                cb["totalSeats"] += dse

        for ch in (entry.get("Chain_details") or []):
            if not isinstance(ch, dict):
                continue
            cname = normalize_chain_name(ch.get("chain") or "")
            cg = float(ch.get("gross") or 0)
            cs = int(ch.get("sold") or 0)
            csh = int(ch.get("shows") or 0)
            cse = int(ch.get("totalSeats") or 0)

            mb = rec["chains"].setdefault(cname, {"gross": 0.0, "sold": 0, "shows": 0, "totalSeats": 0})
            mb["gross"] += cg
            mb["sold"] += cs
            mb["shows"] += csh
            mb["totalSeats"] += cse

            gcb = all_chains.setdefault(cname, {"gross": 0.0, "sold": 0.0, "shows": 0.0, "totalSeats": 0.0})
            gcb["gross"] += cg
            gcb["sold"] += cs
            gcb["shows"] += csh
            gcb["totalSeats"] += cse

    movies_list = list(grouped.values())
    for rec in movies_list:
        rec["occupancy"] = round((rec["sold"] / rec["totalSeats"]) * 100, 2) if rec["totalSeats"] > 0 else 0.0
        rec["atp"] = round(rec["gross"] / rec["sold"], 0) if rec["sold"] > 0 else 0.0
    movies_list.sort(key=lambda x: (x["gross"], x["sold"]), reverse=True)

    totals["occupancy"] = round((totals["sold"] / totals["totalSeats"]) * 100, 2) if totals["totalSeats"] > 0 else 0.0
    totals["atp"] = round(totals["gross"] / totals["sold"], 0) if totals["sold"] > 0 else 0.0
    totals["movieCount"] = len(movies_list)
    totals["topStates"] = sorted(all_states.items(), key=lambda kv: kv[1]["gross"], reverse=True)[:8]
    totals["topChains"] = sorted(all_chains.items(), key=lambda kv: kv[1]["gross"], reverse=True)[:6]
    totals["lastUpdated"] = str(summary.get("last_updated") or "")
    return movies_list, totals


def fetch_movie_metadata(movie_slug: str) -> Optional[Dict[str, Any]]:
    data = fetch_json(f"{IMAGE_META_BASE}/{movie_slug}/metadata.json", timeout=8)
    return data if isinstance(data, dict) else None


def url_is_live(url: str, timeout: int = 6) -> bool:
    req = urllib.request.Request(
        url,
        method="HEAD",
        headers={"User-Agent": "BFILMY-AutoDesk/1.0 (+https://bfilmy.pages.dev)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return 200 <= resp.status < 300
    except (urllib.error.URLError, urllib.error.HTTPError, TimeoutError, ValueError):
        return False


def resolve_hero_image(movie_slug: Optional[str], meta: Optional[Dict[str, Any]]) -> str:
    """Strictly prioritizes verified landscape (16:9) posters for OG / Google News / Discover."""
    landscape_candidates: List[str] = []
    portrait_candidates: List[str] = []
    if movie_slug and meta and isinstance(meta.get("images"), dict):
        land = meta["images"].get("landscape")
        if isinstance(land, dict):
            if land.get("file"):
                landscape_candidates.append(f"{IMAGE_META_BASE}/{movie_slug}/{land['file']}")
            if isinstance(land.get("sourceUrl"), str) and land["sourceUrl"].startswith("https://"):
                landscape_candidates.append(land["sourceUrl"])
        poster = meta["images"].get("poster")
        if isinstance(poster, dict) and poster.get("file"):
            portrait_candidates.append(f"{IMAGE_META_BASE}/{movie_slug}/{poster['file']}")
    if movie_slug:
        landscape_candidates.append(f"{IMAGE_META_BASE}/{movie_slug}/landscape-poster.jpg")
        portrait_candidates.append(f"{IMAGE_META_BASE}/{movie_slug}/poster.jpg")

    seen = set()
    for url in landscape_candidates + portrait_candidates:
        if url in seen:
            continue
        seen.add(url)
        if url_is_live(url):
            return url
    return DEFAULT_BANNER




MILESTONES_CR = [10, 25, 50, 75, 100, 125, 150, 200, 250, 300, 350, 400, 500, 600, 750, 1000]


def pick_variant(seed_text: str, options: List[str]) -> str:
    if not options:
        return ""
    h = int(hashlib.sha256(seed_text.encode("utf-8")).hexdigest()[:8], 16)
    return options[h % len(options)]


def compute_signature(payload: Dict[str, Any]) -> str:
    canonical = json.dumps(payload, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16]


def load_existing_doc(file_path: str) -> Optional[Dict[str, Any]]:
    if not os.path.exists(file_path):
        return None
    try:
        with open(file_path, "r", encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) else None
    except (OSError, json.JSONDecodeError):
        return None


def get_occupancy_tone(occ: float, seed: str) -> Tuple[str, str]:
    if occ >= 60:
        return "packed", pick_variant(seed, ["near-capacity turnout", "packed theatres", "electrifying footfalls"])
    if occ >= 40:
        return "strong", pick_variant(seed, ["robust occupancy", "crowded halls", "strong audience turnout"])
    if occ >= 25:
        return "healthy", pick_variant(seed, ["healthy occupancy", "solid turnout", "steady footfalls"])
    if occ >= 15:
        return "moderate", pick_variant(seed, ["moderate occupancy", "measured footfalls", "selective turnout"])
    return "muted", pick_variant(seed, ["muted occupancy", "low footfalls", "quiet theatrical turnout"])


def get_show_scale_label(shows: int, seed: str) -> str:
    if shows >= 15000:
        return pick_variant(seed, ["massive nationwide showcase", "expansive pan-India rollout"])
    if shows >= 7500:
        return pick_variant(seed, ["wide theatrical footprint", "broad nationwide presence"])
    if shows >= 3000:
        return pick_variant(seed, ["substantial screen presence", "healthy theatrical spread"])
    if shows >= 1000:
        return pick_variant(seed, ["focused circuit release", "targeted theatrical footprint"])
    return pick_variant(seed, ["limited theatrical run", "boutique screen count"])


def get_day_context(d: date) -> str:
    wd = d.weekday()  # Mon=0 .. Sun=6
    if wd == 4:
        return "Friday"
    if wd == 5:
        return "Saturday"
    if wd == 6:
        return "Sunday"
    if wd == 0:
        return "Monday"
    return f"{d.strftime('%A')} weekday"


def get_dod_phrase(today_gross: float, prev_gross: float, seed: str) -> Tuple[Optional[float], str]:
    if prev_gross <= 0:
        return None, ""
    pct = ((today_gross - prev_gross) / prev_gross) * 100.0
    abs_pct = abs(pct)
    if pct >= 35:
        verb = pick_variant(seed, ["surges", "jumps dramatically", "roars ahead"])
        return pct, f"{verb} {abs_pct:.1f}% over the previous day"
    if pct >= 12:
        verb = pick_variant(seed, ["climbs sharply", "jumps", "gains strong traction"])
        return pct, f"{verb} {abs_pct:.1f}% day-over-day"
    if pct >= 2:
        verb = pick_variant(seed, ["edges higher", "builds steadily", "ticks up"])
        return pct, f"{verb} {abs_pct:.1f}% compared to the prior day"
    if pct >= -5:
        verb = pick_variant(seed, ["holds firm", "stays remarkably steady", "maintains flat momentum"])
        return pct, f"{verb} ({pct:+.1f}% vs. previous day)"
    if pct >= -20:
        verb = pick_variant(seed, ["posts a controlled dip", "eases slightly", "records a reasonable hold"])
        return pct, f"{verb} ({pct:.1f}% day-over-day)"
    if pct >= -40:
        verb = pick_variant(seed, ["cools off", "slows down", "sees a noticeable drop"])
        return pct, f"{verb} ({pct:.1f}% day-over-day)"
    verb = pick_variant(seed, ["drops steeply", "tumbles", "suffers a sharp fall"])
    return pct, f"{verb} ({pct:.1f}% day-over-day)"


def detect_milestone_crossed(total_gross: float, today_gross: float) -> Tuple[Optional[int], Optional[int], float]:
    total_cr = total_gross / 1e7
    prev_cr = max(0.0, (total_gross - today_gross) / 1e7)
    crossed: Optional[int] = None
    for m in MILESTONES_CR:
        if prev_cr < m <= total_cr:
            crossed = m
    next_m: Optional[int] = None
    for m in MILESTONES_CR:
        if total_cr < m:
            next_m = m
            break
    gap = max(0.0, (next_m - total_cr)) if next_m else 0.0
    return crossed, next_m, gap


def get_demand_pulse(ff: int, hf: int, shows: int) -> Tuple[float, str]:
    if shows <= 0:
        return 0.0, ""
    hot_pct = ((ff + hf) / shows) * 100.0
    if hot_pct >= 25:
        return hot_pct, "surging peak-hour sellouts"
    if hot_pct >= 12:
        return hot_pct, "brisk high-demand pockets"
    if hot_pct >= 5:
        return hot_pct, "steady fast-filling traction"
    return hot_pct, "ample walk-in capacity"


def should_skip_unchanged(
    existing_doc: Optional[Dict[str, Any]],
    new_sig: str,
    new_gross: float = 0.0,
    new_sold: int = 0,
    is_advance: bool = False,
) -> bool:
    if not existing_doc:
        return False
    prev_meta = existing_doc.get("meta") or {}
    if prev_meta.get("dataSignature") == new_sig:
        return True
    if is_advance:
        prev_gross = float(prev_meta.get("rawGross") or 0)
        prev_sold = int(prev_meta.get("rawSold") or 0)
        if prev_gross > 0 and abs(new_gross - prev_gross) < 100_000 and abs(new_sold - prev_sold) < 500:
            return True
    return False


def compute_release_day(report_date: date, meta: Optional[Dict[str, Any]]) -> Optional[int]:
    if not meta or not meta.get("releaseDate"):
        return None
    try:
        rel = date.fromisoformat(str(meta["releaseDate"])[:10])
    except ValueError:
        return None
    day_num = (report_date - rel).days + 1
    if 1 <= day_num <= 120:
        return day_num
    return None




def fmt_date_short(d: date) -> str:
    return f"{d.day} {d.strftime('%b')}"


def estimate_nett(gross: float) -> float:
    # Standard Indian theatrical GST adjustment (18%)
    return float(gross or 0) / 1.18


def extract_movie_day_metrics(
    summary: Optional[Dict[str, Any]],
    movie_canon: str,
    merge_lookup: MergeIndex,
) -> Dict[str, Any]:
    if not isinstance(summary, dict):
        return {"gross": 0.0, "sold": 0, "shows": 0, "totalSeats": 0}
    target_canon = merge_lookup.resolve_canon(movie_canon) or movie_canon
    target_norm = normalize_alias_key(target_canon)
    target_slug = slugify(target_canon)
    gross = 0.0
    sold = 0
    shows = 0
    seats = 0
    for raw_key, entry in (summary.get("movies") or {}).items():
        if not isinstance(entry, dict):
            continue
        base, _, _ = parse_movie_key(raw_key)
        canon = merge_lookup.resolve_canon(base) or base
        if (
            normalize_alias_key(canon) != target_norm
            and slugify(canon) != target_slug
            and not is_safe_fuzzy_match(canon, target_canon)
        ):
            continue
        gross += float(entry.get("gross") or 0)
        sold += int(entry.get("sold") or 0)
        shows += int(entry.get("shows") or 0)
        seats += int(entry.get("totalSeats") or 0)
    return {"gross": gross, "sold": sold, "shows": shows, "totalSeats": seats}


def fetch_movie_daywise_history(
    movie_canon: str,
    report_date: date,
    meta: Optional[Dict[str, Any]],
    merge_lookup: MergeIndex,
    today_ist: date,
    current_day_summary: Optional[Dict[str, Any]] = None,
    day_cache: Optional[Dict[date, Optional[Dict[str, Any]]]] = None,
    max_days: int = 30,
) -> List[Dict[str, Any]]:
    if not meta or not meta.get("releaseDate"):
        return []
    try:
        rel_date = date.fromisoformat(str(meta["releaseDate"])[:10])
    except ValueError:
        return []
    prem_date: Optional[date] = None
    if meta.get("premiereDate"):
        try:
            cand_prem = date.fromisoformat(str(meta["premiereDate"])[:10])
            if cand_prem < rel_date and cand_prem <= report_date:
                prem_date = cand_prem
        except ValueError:
            prem_date = None

    total_days = (report_date - rel_date).days + 1
    if total_days < 0 or total_days > 120:
        return []
    # Allow premiere-only report (report_date == prem_date) cleanly as Day 0
    if total_days == 0 and prem_date is None:
        return []

    start_day = max(1, total_days - max_days + 1) if total_days >= 1 else 1
    run_dates = [rel_date + timedelta(days=i - 1) for i in range(start_day, total_days + 1)] if total_days >= 1 else []
    dates_needed = ([prem_date] if prem_date is not None else []) + run_dates

    cache = day_cache if day_cache is not None else {}
    if current_day_summary is not None:
        cache[report_date] = current_day_summary

    missing_dates = [d for d in dates_needed if d not in cache]
    if missing_dates:
        def _load(d: date) -> Tuple[date, Optional[Dict[str, Any]]]:
            data, _ = load_summary_for_date("daily", d, today_ist)
            return d, data

        with ThreadPoolExecutor(max_workers=6) as ex:
            for d, data in ex.map(_load, missing_dates):
                cache[d] = data

    rows: List[Dict[str, Any]] = []
    if prem_date is not None:
        pm = extract_movie_day_metrics(cache.get(prem_date), movie_canon, merge_lookup)
        if pm["gross"] > 0 or pm["shows"] > 0 or prem_date == report_date:
            rows.append({
                "day": 0,
                "isPremiere": True,
                "label": "Premieres",
                "date": prem_date.isoformat(),
                "dateShort": fmt_date_short(prem_date),
                "gross": pm["gross"],
                "nett": estimate_nett(pm["gross"]),
                "sold": pm["sold"],
                "shows": pm["shows"],
            })

    for day_idx, d in zip(range(start_day, total_days + 1), run_dates):
        metrics = extract_movie_day_metrics(cache.get(d), movie_canon, merge_lookup)
        if metrics["gross"] <= 0 and metrics["shows"] <= 0 and d != report_date:
            continue
        rows.append({
            "day": day_idx,
            "isPremiere": False,
            "label": f"Day {day_idx}",
            "date": d.isoformat(),
            "dateShort": fmt_date_short(d),
            "gross": metrics["gross"],
            "nett": estimate_nett(metrics["gross"]),
            "sold": metrics["sold"],
            "shows": metrics["shows"],
        })
    return rows


def render_daywise_table_html(rows: List[Dict[str, Any]]) -> Tuple[str, Dict[str, Any]]:
    total_gross = sum(r["gross"] for r in rows)
    total_nett = sum(r["nett"] for r in rows)
    total_shows = sum(r["shows"] for r in rows)
    total_sold = sum(r["sold"] for r in rows)

    row_chunks: List[str] = []
    for r in rows:
        day_label = r.get("label") or ("Premieres" if r.get("isPremiere") else "Day " + str(r["day"]))
        row_chunks.append(
            "<tr>"
            f"<td><strong>{esc(day_label)}</strong> ({esc(r['dateShort'])})</td>"
            f'<td class="mono">{esc(fmt_inr_short(r["nett"]))}</td>'
            f'<td class="mono">{esc(fmt_int(r["shows"]))}</td>'
            f'<td class="mono"><strong>{esc(fmt_inr_short(r["gross"]))}</strong></td>'
            "</tr>"
        )
    body_rows = "".join(row_chunks)
    table_html = (
        '<div class="pt-table-wrap">'
        '<table class="pt-table">'
        "<thead><tr>"
        "<th>Day</th>"
        "<th>Nett (Est.)</th>"
        "<th>Shows</th>"
        "<th>Gross</th>"
        "</tr></thead>"
        f"<tbody>{body_rows}</tbody>"
        "<tfoot><tr>"
        "<td><strong>Total</strong></td>"
        f'<td class="mono"><strong>{esc(fmt_inr_short(total_nett))}</strong></td>'
        f'<td class="mono"><strong>{esc(fmt_int(total_shows))}</strong></td>'
        f'<td class="mono"><strong>{esc(fmt_inr_short(total_gross))}</strong></td>'
        "</tr></tfoot>"
        "</table>"
        "</div>"
        "<p><small>Note: Nett figures are estimated using standard 18% GST adjustment on tracked India gross collections.</small></p>"
    )
    totals_info = {
        "totalGross": total_gross,
        "totalNett": total_nett,
        "totalShows": total_shows,
        "totalSold": total_sold,
        "daysCount": len(rows),
    }
    return table_html, totals_info


def make_summary_entry(full_doc: Dict[str, Any]) -> Dict[str, Any]:
    meta = full_doc["meta"]
    hero = full_doc["hero"]
    seo = full_doc["seo"]
    return {
        "slug": meta["slug"],
        "title": hero["title"],
        "shortTitle": hero["shortTitle"],
        "summary": hero["summary"],
        "description": seo["description"],
        "excerpt": hero["excerpt"],
        "image": hero["image"],
        "thumbnail": hero["thumbnail"],
        "coverImage": hero["coverImage"],
        "ogImage": hero["image"],
        "heroPosition": hero.get("heroPosition", "center center"),
        "date": meta["date"],
        "isoDate": meta["isoDate"],
        "updated": meta["updated"],
        "updatedISO": meta["updatedISO"],
        "published": True,
        "featured": meta.get("featured", False),
        "trending": meta.get("trending", False),
        "editorPick": meta.get("editorPick", False),
        "breaking": meta.get("breaking", False),
        "priority": meta.get("priority", 2),
        "language": "en",
        "region": "IN",
        "exclusive": False,
        "review": False,
        "author": full_doc["author"],
        "category": meta["category"],
        "subcategory": meta["subcategory"],
        "categories": meta["categories"],
        "tags": meta["tags"],
        "breadcrumbs": meta["breadcrumbs"],
        "metrics": full_doc["metrics"],
        "theme": full_doc["theme"],
        "movie": full_doc.get("movie"),
        "boxOffice": full_doc.get("boxOffice"),
    }


def load_existing_iso_date(file_path: str) -> Optional[str]:
    if not os.path.exists(file_path):
        return None
    try:
        with open(file_path, "r", encoding="utf-8") as f:
            doc = json.load(f)
        return (doc.get("meta") or {}).get("isoDate") or doc.get("isoDate")
    except (OSError, json.JSONDecodeError):
        return None


def build_daily_roundup(
    report_date: date,
    movies: List[Dict[str, Any]],
    totals: Dict[str, Any],
    now_ist: datetime,
    hero_image: str,
    existing_iso: Optional[str],
) -> Dict[str, Any]:
    slug = f"all-india-box-office-report-{fmt_date_slug(report_date)}"
    date_long = fmt_date_long(report_date)
    date_iso_str = report_date.isoformat()
    pub_iso = existing_iso or now_ist.isoformat(timespec="seconds")
    upd_iso = now_ist.isoformat(timespec="seconds")
    top10 = [m for m in movies if m["gross"] > 0 or m["sold"] > 0][:10]
    leader = top10[0] if top10 else None
    runner_up = top10[1] if len(top10) > 1 else None
    total_gross = float(totals["gross"] or 0)
    total_gross_str = fmt_inr_short(total_gross)

    leader_share = (leader["gross"] / total_gross * 100.0) if (leader and total_gross > 0) else 0.0
    occ_tier, occ_phrase = get_occupancy_tone(totals["occupancy"], slug)
    scale_phrase = get_show_scale_label(totals["shows"], slug)
    hot_pct, demand_phrase = get_demand_pulse(totals["fastfilling"], totals["housefull"], totals["shows"])
    day_ctx = get_day_context(report_date)

    top_state = totals["topStates"][0] if totals.get("topStates") else None
    top_state_share = (top_state[1]["gross"] / total_gross * 100.0) if (top_state and total_gross > 0) else 0.0
    top_chain = totals["topChains"][0] if totals.get("topChains") else None
    top_chain_share = (top_chain[1]["gross"] / total_gross * 100.0) if (top_chain and total_gross > 0) else 0.0

    if leader and leader_share >= 50:
        lead_verb = pick_variant(slug, ["dominates", "commands", "rules"])
        title = f"India Box Office ({date_long}): {leader['name']} {lead_verb.title()} With {fmt_inr_short(leader['gross'])} ({leader_share:.0f}% Share)"
    elif leader:
        lead_verb = pick_variant(slug, ["leads", "tops", "heads"])
        title = f"India Box Office ({date_long}): {total_gross_str} Tracked as {leader['name']} {lead_verb.title()} Chart"
    else:
        title = f"India Box Office Report ({date_long}): {total_gross_str} Tracked Across {totals['movieCount']} Titles"
    if len(title) > 108 and leader:
        title = f"India Box Office ({date_long}): {leader['name']} Leads {total_gross_str} Slate"

    short_title = f"India BO: {total_gross_str}"
    dominance_line = (
        f"accounting for {leader_share:.1f}% of the day's total tracked business"
        if leader_share >= 45
        else f"setting the pace ahead of {runner_up['name']} ({fmt_inr_short(runner_up['gross'])})"
        if runner_up
        else "setting the pace nationwide"
    )
    summary = (
        f"India recorded {total_gross_str} in tracked box office gross on {day_ctx}, {date_long}, "
        f"powered by {occ_phrase} ({totals['occupancy']:.2f}%) and {fmt_int(totals['sold'])} admissions "
        f"across {fmt_int(totals['shows'])} shows"
        + (f", with {leader['name']} {dominance_line}." if leader else ".")
    )
    excerpt = (
        f"{total_gross_str} gross • {fmt_int(totals['sold'])} tickets • {totals['occupancy']:.2f}% occ. • "
        f"{leader['name']} holds {leader_share:.1f}% share." if leader else
        f"{total_gross_str} gross • {fmt_int(totals['sold'])} tickets • {totals['occupancy']:.2f}% occ."
    )

    tracker_url = f"{SITE_ORIGIN}/live-boxoffice/?date={date_iso_str}"
    movie_bullets = "".join(
        f"<li><strong>{i}. {esc(m['name'])}</strong>: {esc(fmt_inr_short(m['gross']))} gross"
        + (f" ({(m['gross']/total_gross*100):.1f}% share)" if total_gross > 0 else "")
        + f" · {esc(fmt_int(m['sold']))} tickets · {esc(fmt_int(m['shows']))} shows · {m['occupancy']:.2f}% occ.</li>"
        for i, m in enumerate(top10, 1)
    )
    state_bullets = "".join(
        f"<li><strong>{esc(st)}</strong>: {esc(fmt_inr_short(vals['gross']))}"
        + (f" ({(vals['gross']/total_gross*100):.1f}%)" if total_gross > 0 else "")
        + f" · {esc(fmt_int(int(vals['sold'])))} tickets</li>"
        for st, vals in totals["topStates"][:6]
        if vals["gross"] > 0
    )
    chain_bullets = "".join(
        f"<li><strong>{esc(ch)}</strong>: {esc(fmt_inr_short(vals['gross']))}"
        + (f" ({(vals['gross']/total_gross*100):.1f}%)" if total_gross > 0 else "")
        + f" · {esc(fmt_int(int(vals['sold'])))} tickets · {esc(fmt_int(int(vals['shows'])))} shows</li>"
        for ch, vals in totals["topChains"][:5]
        if vals["gross"] > 0
    )
    link_items = [{"title": f"Open Live India Box Office Tracker ({date_long})", "url": tracker_url}]
    for m in top10[:3]:
        link_items.append({"title": f"{m['name']} Full Box Office Tracker", "url": f"{SITE_ORIGIN}/movie/{m['slug']}"})

    bo_fields: Dict[str, Any] = {
        "reportDate": date_long,
        "dayType": day_ctx,
        "trackedGross": total_gross_str,
        "ticketsSold": fmt_int(totals["sold"]),
        "totalShows": fmt_int(totals["shows"]),
        "overallOccupancy": f"{totals['occupancy']:.2f}%",
        "demandPulse": demand_phrase.title(),
        "averageTicketPrice": f"₹{int(totals['atp'])}",
        "activeTitles": str(totals["movieCount"]),
        "fastFillingShows": fmt_int(totals["fastfilling"]),
        "housefullShows": fmt_int(totals["housefull"]),
        "dataUpdated": totals.get("lastUpdated") or fmt_ist_label(now_ist),
    }
    if leader:
        bo_fields["topMovie"] = f"{leader['name']} ({fmt_inr_short(leader['gross'])}, {leader_share:.1f}% share)"

    sig = compute_signature({
        "gross": round(total_gross, -3),
        "sold": totals["sold"],
        "shows": totals["shows"],
        "occ": round(totals["occupancy"], 2),
        "top": [(m["slug"], round(m["gross"], -3)) for m in top10[:5]],
    })
    editorial_signals = [f"occ-{occ_tier}", f"hot-{round(hot_pct)}pct", "leader-dominant" if leader_share >= 50 else "competitive-slate"]

    sections: List[Dict[str, Any]] = [
        {
            "type": "intro",
            "content": (
                f"<p>Indian exhibition circuits posted <strong>{esc(total_gross_str)}</strong> across a {esc(scale_phrase)} "
                f"on {esc(day_ctx)}, {esc(date_long)}, converting <strong>{esc(fmt_int(totals['sold']))}</strong> "
                f"ticket admissions over <strong>{esc(fmt_int(totals['shows']))}</strong> shows.</p>"
                f"<p>Market-wide performance reflected <strong>{esc(occ_phrase)}</strong> at "
                f"<strong>{totals['occupancy']:.2f}%</strong> (ATP ₹{int(totals['atp'])}), marked by {esc(demand_phrase)} "
                f"({esc(fmt_int(totals['fastfilling']))} fast-filling and {esc(fmt_int(totals['housefull']))} housefull shows)"
                + (f", while <strong>{esc(leader['name'])}</strong> led with {esc(fmt_inr_short(leader['gross']))} ({leader_share:.1f}% market share)." if leader else ".")
                + "</p>"
            ),
        },
        {"type": "heading", "title": f"Top 10 Movies on {date_long}"},
        {
            "type": "content",
            "content": (
                f"<ul>{movie_bullets}</ul>"
                "<p>Each figure consolidates all tracked formats and language versions from BFILMY's live circuit feed.</p>"
            ),
        },
    ]
    if state_bullets:
        state_note = (
            f"<p><strong>{esc(top_state[0])}</strong> anchored regional collections with "
            f"<strong>{top_state_share:.1f}%</strong> of tracked national gross.</p>"
            if top_state
            else ""
        )
        sections.extend([
            {"type": "heading", "title": "Top Performing States"},
            {"type": "content", "content": f"<ul>{state_bullets}</ul>{state_note}"},
        ])
    if chain_bullets:
        chain_note = (
            f"<p>Among exhibition chains, <strong>{esc(top_chain[0])}</strong> drove "
            f"<strong>{top_chain_share:.1f}%</strong> of reported gross revenue.</p>"
            if top_chain
            else ""
        )
        sections.extend([
            {"type": "heading", "title": "Exhibition Chain Breakdown"},
            {"type": "content", "content": f"<ul>{chain_bullets}</ul>{chain_note}"},
        ])
    sections.extend([
        {
            "type": "quote",
            "content": (
                f"{total_gross_str} on {date_long} · {fmt_int(totals['sold'])} tickets · {occ_phrase.capitalize()} "
                f"({totals['occupancy']:.2f}%)"
                + (f" · {leader['name']} holds {leader_share:.1f}% share." if leader else ".")
            ),
        },
        {"type": "links", "title": "Live Trackers & Related Pages", "links": link_items},
    ])

    canonical = f"{SITE_ORIGIN}/article/{slug}"
    tags = ["India Box Office", "Daily Box Office Report", "Box Office Collection", date_long] + [m["name"] for m in top10[:5]]
    return {
        "seo": {
            "title": title,
            "metaTitle": title,
            "description": summary,
            "canonical": canonical,
            "focusKeyword": f"India Box Office {date_long}",
            "keywords": [
                "India box office collection",
                f"box office report {date_long}",
                "daily box office India",
                "PVR INOX Cinepolis collections",
            ] + [f"{m['name']} box office" for m in top10[:4]],
            "newsKeywords": ["India Box Office", "Daily Collections"] + [m["name"] for m in top10[:3]],
            "robots": "index,follow,max-image-preview:large,max-snippet:-1,max-video-preview:-1",
            "schemaType": "NewsArticle",
        },
        "meta": {
            "slug": slug,
            "published": True,
            "featured": True,
            "trending": True,
            "editorPick": True,
            "breaking": False,
            "priority": 1,
            "language": "en",
            "region": "IN",
            "category": "Box Office",
            "subcategory": "Daily Report",
            "categories": ["Box Office", "Daily Report", "India"],
            "tags": tags,
            "breadcrumbs": ["Home", "Articles", "Box Office", f"India Report {date_long}"],
            "date": date_long,
            "isoDate": pub_iso,
            "updated": fmt_ist_label(now_ist),
            "updatedISO": upd_iso,
            "dataSignature": sig,
            "rawGross": round(total_gross, 2),
            "rawSold": totals["sold"],
            "editorialSignals": editorial_signals,
        },
        "theme": {"accentColor": "#dc2626", "themeColor": "#050816"},
        "hero": {
            "title": title,
            "shortTitle": short_title,
            "summary": summary,
            "excerpt": excerpt,
            "image": hero_image,
            "thumbnail": hero_image,
            "coverImage": hero_image,
            "heroPosition": "center center",
        },
        "author": {"name": "BFILMY Editorial Team", "slug": "bfilmy-editorial-team", "role": "Trade Analysis & Box Office Tracking"},
        "metrics": {"views": "0", "likes": "0", "shares": "0", "comments": 0, "engagement": "Live"},
        "movie": {"name": leader["name"], "language": next(iter(leader["languages"].keys()), "Multi-Language")} if leader else None,
        "boxOffice": bo_fields,
        "sections": sections,
    }

def build_movie_spotlight(
    movie: Dict[str, Any],
    report_date: date,
    now_ist: datetime,
    meta: Optional[Dict[str, Any]],
    hero_image: str,
    existing_iso: Optional[str],
    rank: int,
    daywise_rows: Optional[List[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    date_long = fmt_date_long(report_date)
    eff_prem_str = normalize_iso_date(meta.get("premiereDate")) if meta else None
    is_premiere_report = bool(eff_prem_str and report_date.isoformat() == eff_prem_str)
    day_num = 0 if is_premiere_report else compute_release_day(report_date, meta)
    day_tag = "Premieres (Day 0)" if is_premiere_report else (f"Day {day_num}" if day_num else date_long)
    day_slug = "premieres" if is_premiere_report else (f"day-{day_num}" if day_num else fmt_date_slug(report_date))
    slug = f"{movie['slug']}-{day_slug}-india-box-office-{fmt_date_slug(report_date)}"
    gross_val = float(movie["gross"] or 0)
    gross_str = fmt_inr_short(gross_val)
    pub_iso = existing_iso or now_ist.isoformat(timespec="seconds")
    upd_iso = now_ist.isoformat(timespec="seconds")

    occ_tier, occ_phrase = get_occupancy_tone(movie["occupancy"], slug)
    scale_phrase = get_show_scale_label(movie["shows"], slug)
    hot_pct, demand_phrase = get_demand_pulse(movie["fastfilling"], movie["housefull"], movie["shows"])
    day_ctx = get_day_context(report_date)

    total_dw_gross = sum(r["gross"] for r in daywise_rows) if daywise_rows else gross_val
    prev_day_gross = daywise_rows[-2]["gross"] if (daywise_rows and len(daywise_rows) >= 2) else 0.0
    dod_pct, dod_phrase = get_dod_phrase(gross_val, prev_day_gross, slug)
    crossed_m, next_m, next_gap = detect_milestone_crossed(total_dw_gross, gross_val) if daywise_rows else (None, None, 0.0)

    # Smart headline selection driven by milestone > strong surge/hold > standard day report
    if crossed_m:
        title = f"{movie['name']} Crosses ₹{crossed_m} Crore Mark on {day_tag}: {gross_str} Added Across India"
    elif dod_pct is not None and dod_pct >= 20:
        title = f"{movie['name']} Surges {dod_pct:.0f}% on {day_tag}: {gross_str} India Box Office"
    elif dod_pct is not None and -5 <= dod_pct <= 5 and day_num and day_num >= 2:
        title = f"{movie['name']} Holds Firm on {day_tag}: {gross_str} Tracked Across India"
    elif daywise_rows and total_dw_gross >= 10_000_000:
        title = f"{movie['name']} {day_tag} Box Office: {gross_str} Added, Total Hits {fmt_inr_short(total_dw_gross)}"
    else:
        title = f"{movie['name']} {day_tag} Box Office Collection: {gross_str} Tracked Across India"
    if len(title) > 108:
        title = f"{movie['name']} {day_tag} Box Office: {gross_str} India Gross"
    short_title = f"{movie['name']}: {gross_str}"

    lang_sorted = sorted(movie["languages"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    fmt_sorted = sorted(movie["formats"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    state_sorted = sorted(movie["states"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    city_sorted = sorted(movie["cities"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    chain_sorted = sorted(movie["chains"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    primary_lang = lang_sorted[0][0] if lang_sorted else "Multi-Language"
    primary_lang_share = (lang_sorted[0][1]["gross"] / gross_val * 100.0) if (lang_sorted and gross_val > 0) else 0.0
    top_state = state_sorted[0] if state_sorted else None
    top_state_share = (top_state[1]["gross"] / gross_val * 100.0) if (top_state and gross_val > 0) else 0.0
    top_chain = chain_sorted[0] if chain_sorted else None
    top_chain_share = (top_chain[1]["gross"] / gross_val * 100.0) if (top_chain and gross_val > 0) else 0.0

    summary = (
        f"{movie['name']} posted {gross_str} in tracked India gross on {day_ctx}, {date_long}"
        + (f" ({day_tag})" if day_num else "")
        + (f" — {dod_phrase}" if dod_phrase else "")
        + f" — with {occ_phrase} ({movie['occupancy']:.2f}%) across {fmt_int(movie['shows'])} shows"
        + (f", lifting its cumulative total to {fmt_inr_short(total_dw_gross)}." if daywise_rows else ".")
    )
    excerpt = (
        f"{gross_str} on {day_tag}"
        + (f" ({dod_pct:+.1f}% DoD)" if dod_pct is not None else "")
        + (f" • Total: {fmt_inr_short(total_dw_gross)}" if daywise_rows else "")
        + f" • {movie['occupancy']:.2f}% occupancy."
    )

    def _bullets_with_share(items: List[Tuple[str, Dict[str, Any]]], show_shows: bool = True) -> str:
        out = []
        for lbl, v in items[:6]:
            if v["gross"] <= 0 and v["sold"] <= 0:
                continue
            sh = f" ({(v['gross']/gross_val*100):.1f}%)" if (gross_val > 0 and v["gross"] > 0) else ""
            tail = f" · {esc(fmt_int(v['shows']))} shows" if show_shows else ""
            out.append(f"<li><strong>{esc(lbl)}</strong>: {esc(fmt_inr_short(v['gross']))}{sh} · {esc(fmt_int(v['sold']))} tickets{tail}</li>")
        return "".join(out)

    lang_bullets = _bullets_with_share(lang_sorted)
    fmt_bullets = _bullets_with_share(fmt_sorted)
    state_bullets = _bullets_with_share(state_sorted, show_shows=False)
    city_bullets = "".join(
        f"<li><strong>{esc(ct)}</strong> ({esc(v['state'])}): {esc(fmt_inr_short(v['gross']))} · {esc(fmt_int(v['sold']))} tickets</li>"
        for ct, v in city_sorted[:6]
        if v["gross"] > 0
    )
    chain_bullets = _bullets_with_share(chain_sorted)

    bo_fields: Dict[str, Any] = {
        "trackedGross": gross_str,
        "ticketsSold": fmt_int(movie["sold"]),
        "totalShows": fmt_int(movie["shows"]),
        "occupancy": f"{movie['occupancy']:.2f}%",
        "demandPulse": demand_phrase.title(),
        "averageTicketPrice": f"₹{int(movie['atp'])}",
        "fastFillingShows": fmt_int(movie["fastfilling"]),
        "housefullShows": fmt_int(movie["housefull"]),
        "chartRank": f"#{rank} India",
    }
    if day_num:
        bo_fields["releaseDay"] = day_tag
    if dod_pct is not None:
        bo_fields["dayOverDayTrend"] = f"{dod_pct:+.1f}%"
    if crossed_m:
        bo_fields["milestoneCrossed"] = f"₹{crossed_m} Crore"
    if next_m and next_gap > 0:
        bo_fields["nextMilestoneWatch"] = f"₹{next_gap:.2f} Crore away from ₹{next_m} Crore"

    if daywise_rows:
        _, dw_totals = render_daywise_table_html(daywise_rows)
        bo_fields["totalTrackedIndiaGross"] = fmt_inr_short(dw_totals["totalGross"])
        bo_fields["totalTrackedIndiaNettEst"] = fmt_inr_short(dw_totals["totalNett"])
        bo_fields["totalTrackedShows"] = fmt_int(dw_totals["totalShows"])
        bo_fields["dayWise"] = {
            (f"premieres ({r['dateShort']})" if r.get("isPremiere") else f"day{r['day']} ({r['dateShort']})"): f"Nett {fmt_inr_short(r['nett'])} | {fmt_int(r['shows'])} shows | Gross {fmt_inr_short(r['gross'])}"
            for r in daywise_rows
        }

    for lg, v in lang_sorted[:4]:
        if v["gross"] > 0:
            bo_fields[f"{slugify(lg).replace('-', '')}Gross"] = fmt_inr_short(v["gross"])
    for st, v in state_sorted[:4]:
        if v["gross"] > 0:
            bo_fields[f"{slugify(st).replace('-', '')}Gross"] = fmt_inr_short(v["gross"])

    movie_meta_obj: Dict[str, Any] = {
        "name": movie["name"],
        "language": primary_lang,
        "formats": [fm for fm, _ in fmt_sorted[:5]],
    }
    if meta:
        for mk, ok in [("genres", "genres"), ("duration", "runtime"), ("releaseDate", "releaseDate"), ("premiereDate", "premiereDate"), ("rating", "certification")]:
            if meta.get(mk):
                movie_meta_obj[ok] = meta[mk]
        if meta.get("_overrideSource"):
            movie_meta_obj["source"] = meta["_overrideSource"].get("releaseDate")

    eff_name = str(movie["name"])
    eff_rel = str((meta or {}).get("releaseDate") or "")
    eff_prem = str((meta or {}).get("premiereDate") or "")
    sig = compute_signature({
        "gross": round(gross_val, -3),
        "sold": movie["sold"],
        "shows": movie["shows"],
        "occ": round(movie["occupancy"], 2),
        "dw_total": round(total_dw_gross, -3),
        "dw_days": len(daywise_rows or []),
        "effectiveName": eff_name,
        "effectiveReleaseDate": eff_rel,
        "effectivePremiereDate": eff_prem,
    })
    editorial_signals = [f"rank-{rank}", f"occ-{occ_tier}", f"hot-{round(hot_pct)}pct"]
    if day_num:
        editorial_signals.append(f"day-{day_num}")
    if crossed_m:
        editorial_signals.append(f"milestone-{crossed_m}cr")

    milestone_sentence = ""
    if crossed_m:
        milestone_sentence = f" The haul also pushed <strong>{esc(movie['name'])}</strong> past the <strong>₹{crossed_m} Crore</strong> tracked gross milestone" + (f" (now ₹{next_gap:.2f} Crore shy of ₹{next_m} Crore)." if next_m else ".")
    elif next_m and next_gap > 0 and daywise_rows:
        milestone_sentence = f" It now stands <strong>₹{next_gap:.2f} Crore</strong> away from the <strong>₹{next_m} Crore</strong> tracked gross mark."

    intro_html = (
        f"<p><strong>{esc(movie['name'])}</strong> held the <strong>#{rank}</strong> spot on BFILMY's tracked India chart "
        f"on {esc(day_ctx)}, {esc(date_long)}" + (f" ({esc(day_tag)})" if day_num else "")
        + f", collecting <strong>{esc(gross_str)}</strong> across a {esc(scale_phrase)}."
        + (f" Business {esc(dod_phrase)}." if dod_phrase else "")
        + "</p>"
        f"<p>The release sold <strong>{esc(fmt_int(movie['sold']))}</strong> tickets over "
        f"<strong>{esc(fmt_int(movie['shows']))}</strong> shows, registering <strong>{esc(occ_phrase)}</strong> "
        f"({movie['occupancy']:.2f}%) and {esc(demand_phrase)} with {esc(fmt_int(movie['fastfilling']))} fast-filling "
        f"and {esc(fmt_int(movie['housefull']))} housefull shows.{milestone_sentence}</p>"
    )

    sections: List[Dict[str, Any]] = [
        {"type": "intro", "content": intro_html},
        *(
            [
                {"type": "heading", "title": f"{movie['name']} Day-Wise Box Office Collection"},
                {"type": "content", "content": render_daywise_table_html(daywise_rows)[0]},
            ]
            if daywise_rows
            else []
        ),
        {"type": "heading", "title": "Language-Wise & Format Breakdown"},
        {
            "type": "content",
            "content": (
                (f"<p><strong>{esc(primary_lang)}</strong> drove <strong>{primary_lang_share:.1f}%</strong> of the film's day revenue.</p>" if primary_lang_share > 0 else "")
                + (f"<p><strong>By Language</strong></p><ul>{lang_bullets}</ul>" if lang_bullets else "")
                + (f"<p><strong>By Format</strong></p><ul>{fmt_bullets}</ul>" if fmt_bullets else "")
            ),
        },
    ]
    if state_bullets:
        state_lead = (
            f"<p><strong>{esc(top_state[0])}</strong> led domestic circuits with <strong>{top_state_share:.1f}%</strong> of tracked gross.</p>"
            if top_state
            else ""
        )
        sections.extend([
            {"type": "heading", "title": "Leading States & Circuits"},
            {"type": "content", "content": f"<ul>{state_bullets}</ul>{state_lead}"},
        ])
    if city_bullets:
        sections.extend([
            {"type": "heading", "title": "Top Cities"},
            {"type": "content", "content": f"<ul>{city_bullets}</ul>"},
        ])
    if chain_bullets:
        chain_lead = (
            f"<p><strong>{esc(top_chain[0])}</strong> contributed <strong>{top_chain_share:.1f}%</strong> of tracked chain collections.</p>"
            if top_chain
            else ""
        )
        sections.extend([
            {"type": "heading", "title": "Multiplex & Chain Performance"},
            {"type": "content", "content": f"<ul>{chain_bullets}</ul>{chain_lead}"},
        ])
    sections.extend([
        {
            "type": "quote",
            "content": (
                f"{movie['name']} ({day_tag}): {gross_str} tracked gross · {occ_phrase.capitalize()} ({movie['occupancy']:.2f}%)"
                + (f" · {dod_pct:+.1f}% day-over-day" if dod_pct is not None else "")
                + (f" · Cumulative total {fmt_inr_short(total_dw_gross)}." if daywise_rows else ".")
            ),
        },
        {
            "type": "links",
            "title": "Live Trackers & Day-Wise Data",
            "links": [
                {"title": f"{movie['name']} Full Run Tracker", "url": f"{SITE_ORIGIN}/movie/{movie['slug']}"},
                {"title": f"India Live Box Office ({date_long})", "url": f"{SITE_ORIGIN}/live-boxoffice/?date={report_date.isoformat()}"},
                {"title": "India Advance Bookings Tracker", "url": f"{SITE_ORIGIN}/advance-bookings/"},
            ],
        },
    ])

    canonical = f"{SITE_ORIGIN}/article/{slug}"
    tags = [movie["name"], f"{movie['name']} Box Office", day_tag, primary_lang, "India Box Office"]
    if crossed_m:
        tags.append(f"₹{crossed_m} Crore Club")

    return {
        "seo": {
            "title": title,
            "metaTitle": title,
            "description": summary,
            "canonical": canonical,
            "focusKeyword": f"{movie['name']} {day_tag} Box Office",
            "keywords": [
                f"{movie['name']} box office collection",
                f"{movie['name']} {day_tag} collection",
                f"{movie['name']} India gross",
                f"{movie['name']} day wise collection",
                f"{movie['name']} occupancy",
            ],
            "newsKeywords": [movie["name"], "Box Office Collection", day_tag, primary_lang],
            "robots": "index,follow,max-image-preview:large,max-snippet:-1,max-video-preview:-1",
            "schemaType": "NewsArticle",
        },
        "meta": {
            "slug": slug,
            "published": True,
            "featured": rank == 1,
            "trending": True,
            "editorPick": rank == 1 or bool(crossed_m),
            "breaking": rank == 1 or bool(crossed_m),
            "priority": 1 if (rank == 1 or crossed_m) else 2,
            "language": "en",
            "region": "IN",
            "category": "Box Office",
            "subcategory": f"{day_tag} Collection",
            "categories": ["Box Office", "India", primary_lang],
            "tags": tags,
            "breadcrumbs": ["Home", "Articles", "Box Office", short_title],
            "date": date_long,
            "isoDate": pub_iso,
            "updated": fmt_ist_label(now_ist),
            "updatedISO": upd_iso,
            "dataSignature": sig,
            "rawGross": round(gross_val, 2),
            "rawSold": movie["sold"],
            "movieKey": movie["slug"],
            "reportDate": report_date.isoformat(),
            "releaseDate": eff_rel or None,
            "premiereDate": eff_prem or None,
            "editorialSignals": editorial_signals,
        },
        "theme": {"accentColor": "#dc2626", "themeColor": "#050816"},
        "hero": {
            "title": title,
            "shortTitle": short_title,
            "summary": summary,
            "excerpt": excerpt,
            "image": hero_image,
            "thumbnail": hero_image,
            "coverImage": hero_image,
            "heroPosition": "center center",
        },
        "author": {"name": "BFILMY Editorial Team", "slug": "bfilmy-editorial-team", "role": "Trade Analysis & Box Office Tracking"},
        "metrics": {"views": "0", "likes": "0", "shares": "0", "comments": 0, "engagement": "Live"},
        "movie": movie_meta_obj,
        "boxOffice": bo_fields,
        "sections": sections,
    }

def build_advance_report(
    target_date: date,
    movies: List[Dict[str, Any]],
    totals: Dict[str, Any],
    now_ist: datetime,
    hero_image: str,
    existing_iso: Optional[str],
) -> Dict[str, Any]:
    date_long = fmt_date_long(target_date)
    slug = f"india-advance-bookings-report-{fmt_date_slug(target_date)}"
    pub_iso = existing_iso or now_ist.isoformat(timespec="seconds")
    upd_iso = now_ist.isoformat(timespec="seconds")
    top8 = [m for m in movies if m["gross"] > 0 or m["sold"] > 0][:8]
    leader = top8[0] if top8 else None
    total_gross_str = fmt_inr_short(totals["gross"])
    title = (
        f"India Advance Bookings ({date_long}): {leader['name']} Leads With {fmt_inr_short(leader['gross'])}"
        if leader
        else f"India Advance Bookings Report ({date_long}): {total_gross_str} Pre-Sales"
    )
    if len(title) > 108:
        title = f"India Advance Bookings ({date_long}): {total_gross_str} Pre-Sales"
    short_title = f"Advance BO: {fmt_inr_short(totals['gross'])}"
    summary = (
        f"All-India advance bookings for {date_long} reached {total_gross_str} with "
        f"{fmt_int(totals['sold'])} tickets pre-sold across {fmt_int(totals['shows'])} shows "
        f"({totals['occupancy']:.2f}% occupancy)."
    )
    excerpt = f"{total_gross_str} pre-sales • {fmt_int(totals['sold'])} tickets sold • {fmt_int(totals['shows'])} shows."
    tracker_url = f"{SITE_ORIGIN}/advance-bookings/?date={target_date.isoformat()}"
    movie_bullets = "".join(
        f"<li><strong>{i}. {esc(m['name'])}</strong>: {esc(fmt_inr_short(m['gross']))} · "
        f"{esc(fmt_int(m['sold']))} tickets · {esc(fmt_int(m['shows']))} shows · {m['occupancy']:.2f}% occ.</li>"
        for i, m in enumerate(top8, 1)
    )
    chain_bullets = "".join(
        f"<li><strong>{esc(ch)}</strong>: {esc(fmt_inr_short(v['gross']))} · {esc(fmt_int(int(v['sold'])))} tickets</li>"
        for ch, v in totals["topChains"][:5]
        if v["gross"] > 0
    )
    canonical = f"{SITE_ORIGIN}/article/{slug}"
    return {
        "seo": {
            "title": title,
            "metaTitle": title,
            "description": summary,
            "canonical": canonical,
            "focusKeyword": f"India Advance Bookings {date_long}",
            "keywords": [
                "advance booking report India",
                f"advance booking {date_long}",
                "PVR INOX Cinepolis advance bookings",
            ] + [f"{m['name']} advance booking" for m in top8[:3]],
            "newsKeywords": ["Advance Bookings", "Pre-Sales", "India Box Office"] + [m["name"] for m in top8[:2]],
            "robots": "index,follow,max-image-preview:large,max-snippet:-1,max-video-preview:-1",
            "schemaType": "NewsArticle",
        },
        "meta": {
            "slug": slug,
            "published": True,
            "featured": False,
            "trending": True,
            "editorPick": False,
            "breaking": False,
            "priority": 2,
            "language": "en",
            "region": "IN",
            "category": "Advance Bookings",
            "subcategory": "Pre-Sales Report",
            "categories": ["Advance Bookings", "Box Office", "India"],
            "tags": ["Advance Bookings", "Pre-Sales", date_long] + [m["name"] for m in top8[:4]],
            "breadcrumbs": ["Home", "Articles", "Advance Bookings", date_long],
            "dataSignature": compute_signature({"gross": round(totals["gross"], -3), "sold": totals["sold"], "shows": totals["shows"], "occ": round(totals["occupancy"], 2)}),
            "rawGross": round(totals["gross"], 2),
            "rawSold": totals["sold"],
            "date": fmt_date_long(now_ist.date()),
            "isoDate": pub_iso,
            "updated": fmt_ist_label(now_ist),
            "updatedISO": upd_iso,
        },
        "theme": {"accentColor": "#2563eb", "themeColor": "#050816"},
        "hero": {
            "title": title,
            "shortTitle": short_title,
            "summary": summary,
            "excerpt": excerpt,
            "image": hero_image,
            "thumbnail": hero_image,
            "coverImage": hero_image,
            "heroPosition": "center center",
        },
        "author": {
            "name": "BFILMY Editorial Team",
            "slug": "bfilmy-editorial-team",
            "role": "Trade Analysis & Box Office Tracking",
        },
        "metrics": {"views": "0", "likes": "0", "shares": "0", "comments": 0, "engagement": "Live"},
        "movie": {"name": leader["name"]} if leader else None,
        "boxOffice": {
            "targetDate": date_long,
            "reportedAdvanceGross": total_gross_str,
            "ticketsPreSold": fmt_int(totals["sold"]),
            "totalShows": fmt_int(totals["shows"]),
            "occupancy": f"{totals['occupancy']:.2f}%",
            "averageTicketPrice": f"₹{int(totals['atp'])}",
            "dataUpdated": totals.get("lastUpdated") or fmt_ist_label(now_ist),
        },
        "sections": [
            {
                "type": "intro",
                "content": (
                    f"<p>All-India advance bookings for <strong>{esc(date_long)}</strong> stand at "
                    f"<strong>{esc(total_gross_str)}</strong> across <strong>{esc(fmt_int(totals['shows']))}</strong> "
                    f"tracked shows, with <strong>{esc(fmt_int(totals['sold']))}</strong> tickets already sold.</p>"
                ),
            },
            {"type": "heading", "title": f"Top Pre-Sales for {date_long}"},
            {"type": "content", "content": f"<ul>{movie_bullets}</ul>"},
            *(
                [
                    {"type": "heading", "title": "Chain-Wise Pre-Sales"},
                    {"type": "content", "content": f"<ul>{chain_bullets}</ul>"},
                ]
                if chain_bullets
                else []
            ),
            {
                "type": "links",
                "title": "Live Advance Booking Tracker",
                "links": [
                    {"title": f"Open Live Advance Bookings ({date_long})", "url": tracker_url},
                    {"title": "India Live Box Office", "url": f"{SITE_ORIGIN}/live-boxoffice/"},
                ],
            },
        ],
    }



def build_upcoming_advance_spotlight(
    movie: Dict[str, Any],
    show_date: date,
    now_ist: datetime,
    meta: Optional[Dict[str, Any]],
    hero_image: str,
    existing_iso: Optional[str],
    days_out: int,
) -> Dict[str, Any]:
    date_long = fmt_date_long(show_date)
    slug = f"{movie['slug']}-advance-booking-report-{fmt_date_slug(show_date)}"
    gross_str = fmt_inr_short(movie["gross"])
    pub_iso = existing_iso or now_ist.isoformat(timespec="seconds")
    upd_iso = now_ist.isoformat(timespec="seconds")
    countdown = f"In {days_out} Days" if days_out > 1 else "Tomorrow"

    title = f"{movie['name']} Advance Booking ({date_long}): {gross_str} Pre-Sales Tracked"
    if len(title) > 108:
        title = f"{movie['name']} Advance Booking: {gross_str} for {date_long}"
    short_title = f"{movie['name']} Adv: {gross_str}"

    lang_sorted = sorted(movie["languages"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    fmt_sorted = sorted(movie["formats"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    state_sorted = sorted(movie["states"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    city_sorted = sorted(movie["cities"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    chain_sorted = sorted(movie["chains"].items(), key=lambda kv: kv[1]["gross"], reverse=True)
    primary_lang = lang_sorted[0][0] if lang_sorted else "Multi-Language"

    summary = (
        f"Advance bookings for {movie['name']} ({date_long}, {countdown.lower()}) have reached "
        f"{gross_str} across India, with {fmt_int(movie['sold'])} tickets pre-sold across "
        f"{fmt_int(movie['shows'])} shows at {movie['occupancy']:.2f}% occupancy."
    )
    excerpt = (
        f"{gross_str} pre-sales for {date_long} • {fmt_int(movie['sold'])} tickets sold • "
        f"{fmt_int(movie['shows'])} shows tracked • {movie['occupancy']:.2f}% occupancy."
    )

    lang_bullets = "".join(
        f"<li><strong>{esc(lg)}</strong>: {esc(fmt_inr_short(v['gross']))} · {esc(fmt_int(v['sold']))} tickets · {esc(fmt_int(v['shows']))} shows</li>"
        for lg, v in lang_sorted[:6]
        if v["gross"] > 0 or v["sold"] > 0
    )
    fmt_bullets = "".join(
        f"<li><strong>{esc(fm)}</strong>: {esc(fmt_inr_short(v['gross']))} · {esc(fmt_int(v['sold']))} tickets · {esc(fmt_int(v['shows']))} shows</li>"
        for fm, v in fmt_sorted[:6]
        if v["gross"] > 0 or v["sold"] > 0
    )
    state_bullets = "".join(
        f"<li><strong>{esc(st)}</strong>: {esc(fmt_inr_short(v['gross']))} · {esc(fmt_int(v['sold']))} tickets</li>"
        for st, v in state_sorted[:6]
        if v["gross"] > 0
    )
    city_bullets = "".join(
        f"<li><strong>{esc(ct)}</strong> ({esc(v['state'])}): {esc(fmt_inr_short(v['gross']))} · {esc(fmt_int(v['sold']))} tickets</li>"
        for ct, v in city_sorted[:6]
        if v["gross"] > 0
    )
    chain_bullets = "".join(
        f"<li><strong>{esc(ch)}</strong>: {esc(fmt_inr_short(v['gross']))} · {esc(fmt_int(v['sold']))} tickets · {esc(fmt_int(v['shows']))} shows</li>"
        for ch, v in chain_sorted[:5]
        if v["gross"] > 0
    )

    bo_fields: Dict[str, Any] = {
        "showDate": date_long,
        "countdown": countdown,
        "reportedAdvanceGross": gross_str,
        "ticketsPreSold": fmt_int(movie["sold"]),
        "totalShows": fmt_int(movie["shows"]),
        "occupancy": f"{movie['occupancy']:.2f}%",
        "averageTicketPrice": f"₹{int(movie['atp'])}",
        "fastFillingShows": fmt_int(movie["fastfilling"]),
        "housefullShows": fmt_int(movie["housefull"]),
    }
    movie_meta_obj: Dict[str, Any] = {
        "name": movie["name"],
        "language": primary_lang,
        "formats": [fm for fm, _ in fmt_sorted[:5]],
    }
    if meta:
        if meta.get("genres"):
            movie_meta_obj["genres"] = meta["genres"]
        if meta.get("duration"):
            movie_meta_obj["runtime"] = meta["duration"]
        if meta.get("releaseDate"):
            movie_meta_obj["releaseDate"] = meta["releaseDate"]
        if meta.get("premiereDate"):
            movie_meta_obj["premiereDate"] = meta["premiereDate"]
        if meta.get("rating"):
            movie_meta_obj["certification"] = meta["rating"]

    sections: List[Dict[str, Any]] = [
        {
            "type": "intro",
            "content": (
                f"<p>Upcoming release <strong>{esc(movie['name'])}</strong> is building strong pre-sales momentum for "
                f"<strong>{esc(date_long)}</strong> ({esc(countdown.lower())}), with tracked India advance bookings "
                f"reaching <strong>{esc(gross_str)}</strong>.</p>"
                f"<p>So far, <strong>{esc(fmt_int(movie['sold']))}</strong> tickets have been pre-sold across "
                f"<strong>{esc(fmt_int(movie['shows']))}</strong> shows nationwide at "
                f"<strong>{movie['occupancy']:.2f}%</strong> occupancy.</p>"
            ),
        },
        {"type": "heading", "title": "Language & Format Pre-Sales Split"},
        {
            "type": "content",
            "content": (
                (f"<p><strong>By Language</strong></p><ul>{lang_bullets}</ul>" if lang_bullets else "")
                + (f"<p><strong>By Format</strong></p><ul>{fmt_bullets}</ul>" if fmt_bullets else "")
            ),
        },
    ]
    if state_bullets:
        sections.extend([
            {"type": "heading", "title": "Top States Leading Pre-Sales"},
            {"type": "content", "content": f"<ul>{state_bullets}</ul>"},
        ])
    if city_bullets:
        sections.extend([
            {"type": "heading", "title": "Top Cities"},
            {"type": "content", "content": f"<ul>{city_bullets}</ul>"},
        ])
    if chain_bullets:
        sections.extend([
            {"type": "heading", "title": "Chain-Wise Advance Bookings"},
            {"type": "content", "content": f"<ul>{chain_bullets}</ul>"},
        ])
    sections.extend([
        {
            "type": "quote",
            "content": (
                f"{movie['name']} advance bookings for {date_long}: {gross_str} pre-sales • "
                f"{fmt_int(movie['sold'])} tickets sold across {fmt_int(movie['shows'])} shows."
            ),
        },
        {
            "type": "links",
            "title": "Track Live Advance Bookings",
            "links": [
                {"title": f"Open Live Advance Bookings ({date_long})", "url": f"{SITE_ORIGIN}/advance-bookings/?date={show_date.isoformat()}"},
                {"title": f"{movie['name']} Full Tracker", "url": f"{SITE_ORIGIN}/movie/{movie['slug']}"},
                {"title": "India Live Box Office", "url": f"{SITE_ORIGIN}/live-boxoffice/"},
            ],
        },
    ])

    canonical = f"{SITE_ORIGIN}/article/{slug}"
    return {
        "seo": {
            "title": title,
            "metaTitle": title,
            "description": summary,
            "canonical": canonical,
            "focusKeyword": f"{movie['name']} Advance Booking {date_long}",
            "keywords": [
                f"{movie['name']} advance booking",
                f"{movie['name']} advance booking collection",
                f"{movie['name']} pre sales",
                f"{movie['name']} tickets sold",
                "India advance bookings",
            ],
            "newsKeywords": [movie["name"], "Advance Booking", "Pre-Sales", primary_lang],
            "robots": "index,follow,max-image-preview:large,max-snippet:-1,max-video-preview:-1",
            "schemaType": "NewsArticle",
        },
        "meta": {
            "slug": slug,
            "published": True,
            "featured": True,
            "trending": True,
            "editorPick": False,
            "breaking": days_out <= 2,
            "priority": 1,
            "language": "en",
            "region": "IN",
            "category": "Advance Bookings",
            "subcategory": "Upcoming Pre-Sales",
            "categories": ["Advance Bookings", "Box Office", primary_lang],
            "tags": [movie["name"], f"{movie['name']} Advance Booking", "Pre-Sales", primary_lang, date_long],
            "breadcrumbs": ["Home", "Articles", "Advance Bookings", short_title],
            "dataSignature": compute_signature({"gross": round(movie["gross"], -3), "sold": movie["sold"], "shows": movie["shows"], "occ": round(movie["occupancy"], 2), "effectiveName": movie["name"], "effectiveReleaseDate": str((meta or {}).get("releaseDate") or ""), "effectivePremiereDate": str((meta or {}).get("premiereDate") or "")}),
            "movieKey": movie["slug"],
            "reportDate": show_date.isoformat(),
            "rawGross": round(movie["gross"], 2),
            "rawSold": movie["sold"],
            "date": fmt_date_long(now_ist.date()),
            "isoDate": pub_iso,
            "updated": fmt_ist_label(now_ist),
            "updatedISO": upd_iso,
        },
        "theme": {"accentColor": "#2563eb", "themeColor": "#050816"},
        "hero": {
            "title": title,
            "shortTitle": short_title,
            "summary": summary,
            "excerpt": excerpt,
            "image": hero_image,
            "thumbnail": hero_image,
            "coverImage": hero_image,
            "heroPosition": "center center",
        },
        "author": {
            "name": "BFILMY Editorial Team",
            "slug": "bfilmy-editorial-team",
            "role": "Trade Analysis & Box Office Tracking",
        },
        "metrics": {"views": "0", "likes": "0", "shares": "0", "comments": 0, "engagement": "Live"},
        "movie": movie_meta_obj,
        "boxOffice": bo_fields,
        "sections": sections,
    }



# ─────────────────────────────────────────────────────────────────────────────
# International Box Office & Advance Bookings (North America, Nepal, Malaysia, Sri Lanka)
# ─────────────────────────────────────────────────────────────────────────────

def clean_overseas_movie_name(raw_name: str) -> str:
    s = str(raw_name or "").strip()
    s = re.sub(r"\[[^\]]*\]", " ", s)
    s = re.sub(r"\([^)]*\)", " ", s)
    s = re.sub(r"\s+", " ", s).strip(" -–—:|")
    return s or str(raw_name or "").strip()


def fmt_currency(amount: float, currency: str) -> str:
    val = float(amount or 0)
    if currency == "USD":
        if val >= 1_000_000:
            return f"${val / 1_000_000:.2f}M"
        return f"${val:,.0f}"
    if currency == "CAD":
        if val >= 1_000_000:
            return f"CA${val / 1_000_000:.2f}M"
        return f"CA${val:,.0f}"
    if currency == "NPR":
        if val >= 10_000_000:
            return f"N₹{val / 10_000_000:.2f} Cr"
        if val >= 100_000:
            return f"N₹{val / 100_000:.2f} Lakh"
        return f"N₹{val:,.0f}"
    if currency == "MYR":
        if val >= 1_000_000:
            return f"RM {val / 1_000_000:.2f}M"
        return f"RM {val:,.0f}"
    if currency == "LKR":
        if val >= 1_000_000:
            return f"LKR {val / 1_000_000:.2f}M"
        return f"LKR {val:,.0f}"
    return f"{currency} {val:,.0f}"


def _build_overseas_article(
    *,
    region_label: str,
    region_slug: str,
    report_type: str,  # "box-office" | "advance-bookings"
    target_date: date,
    movies: List[Dict[str, Any]],
    totals: Dict[str, Any],
    currency: str,
    tracker_url: str,
    now_ist: datetime,
    merge_lookup: MergeIndex,
    extra_notes_html: str = "",
    secondary_totals: Optional[Dict[str, Any]] = None,
    secondary_currency: str = "",
    secondary_movies: Optional[List[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    date_long = fmt_date_long(target_date)
    is_adv = report_type == "advance-bookings"
    type_label = "Advance Bookings" if is_adv else "Box Office"
    cat_label = "Advance Bookings" if is_adv else "Box Office"
    slug = f"{region_slug}-{report_type}-report-{fmt_date_slug(target_date)}"
    pub_iso = load_existing_iso_date(os.path.join(str(target_date.year), f"{slug}.json")) or now_ist.isoformat(timespec="seconds")
    upd_iso = now_ist.isoformat(timespec="seconds")

    top_movies = [m for m in movies if m["gross"] > 0 or m["sold"] > 0][:10]
    leader = top_movies[0] if top_movies else None
    leader_meta = None
    hero_image = DEFAULT_BANNER
    if leader:
        api_meta = fetch_movie_metadata(leader["slug"])
        leader_meta = resolve_effective_movie_meta(leader["name"], api_meta, merge_lookup)
        leader["name"] = leader_meta["name"]
        hero_image = resolve_hero_image(leader["slug"], leader_meta)

    total_str = fmt_currency(totals["gross"], currency)
    occ_val = (totals["sold"] / totals["seats"] * 100.0) if totals.get("seats", 0) > 0 else 0.0

    if leader:
        leader_str = fmt_currency(leader["gross"], currency)
        if is_adv:
            title = f"{region_label} Advance Bookings ({date_long}): {leader['name']} Leads With {leader_str}"
        else:
            title = f"{region_label} Box Office ({date_long}): {leader['name']} Tops With {leader_str}"
    else:
        title = f"{region_label} {type_label} Report ({date_long}): {total_str}"
    if len(title) > 108:
        title = f"{region_label} {type_label} ({date_long}): {total_str}"

    short_title = f"{region_label}: {total_str}"
    sec_summary = ""
    if secondary_totals and secondary_totals.get("gross", 0) > 0:
        sec_summary = f" Canada tracked an additional {fmt_currency(secondary_totals['gross'], secondary_currency)} across {fmt_int(secondary_totals['shows'])} shows."

    summary = (
        f"{region_label} {type_label.lower()} for {date_long} reached {total_str} "
        f"with {fmt_int(totals['sold'])} tickets across {fmt_int(totals['shows'])} shows "
        f"({occ_val:.2f}% occupancy).{sec_summary}"
    )
    excerpt = f"{total_str} • {fmt_int(totals['sold'])} tickets • {fmt_int(totals['shows'])} shows • {occ_val:.2f}% occupancy."

    rows_html = "".join(
        f"<tr>"
        f"<td><strong>{i}. {esc(m['name'])}</strong></td>"
        f'<td class="mono">{esc(fmt_int(m["shows"]))}</td>'
        f'<td class="mono">{esc(fmt_int(m["sold"]))}</td>'
        f'<td class="mono">{(m["sold"] / m["seats"] * 100.0) if m.get("seats", 0) > 0 else 0.0:.1f}%</td>'
        f'<td class="mono"><strong>{esc(fmt_currency(m["gross"], currency))}</strong></td>'
        f"</tr>"
        for i, m in enumerate(top_movies, 1)
    )
    table_html = (
        '<div class="pt-table-wrap"><table class="pt-table">'
        "<thead><tr><th>Movie</th><th>Shows</th><th>Tickets</th><th>Occ.</th><th>Gross</th></tr></thead>"
        f"<tbody>{rows_html}</tbody>"
        f"<tfoot><tr><td><strong>Total</strong></td>"
        f'<td class="mono"><strong>{esc(fmt_int(totals["shows"]))}</strong></td>'
        f'<td class="mono"><strong>{esc(fmt_int(totals["sold"]))}</strong></td>'
        f'<td class="mono"><strong>{occ_val:.1f}%</strong></td>'
        f'<td class="mono"><strong>{esc(total_str)}</strong></td></tr></tfoot>'
        "</table></div>"
    )

    sections: List[Dict[str, Any]] = [
        {"type": "intro", "content": f"<p>{esc(summary)}</p>"},
        {"type": "heading", "title": f"{region_label} {type_label} Top Movies ({date_long})"},
        {"type": "content", "content": table_html},
    ]

    if secondary_movies and secondary_totals and secondary_totals.get("gross", 0) > 0:
        ca_rows = "".join(
            f"<li><strong>{esc(m['name'])}</strong>: {esc(fmt_currency(m['gross'], secondary_currency))} · {esc(fmt_int(m['sold']))} tickets · {esc(fmt_int(m['shows']))} shows</li>"
            for m in secondary_movies[:8]
            if m["gross"] > 0 or m["sold"] > 0
        )
        sections.extend([
            {"type": "heading", "title": f"Canada Breakdown ({secondary_currency})"},
            {
                "type": "content",
                "content": (
                    f"<p>Canada added <strong>{esc(fmt_currency(secondary_totals['gross'], secondary_currency))}</strong> "
                    f"from <strong>{esc(fmt_int(secondary_totals['sold']))}</strong> tickets across "
                    f"<strong>{esc(fmt_int(secondary_totals['shows']))}</strong> tracked shows.</p>"
                    + (f"<ul>{ca_rows}</ul>" if ca_rows else "")
                ),
            },
        ])

    if extra_notes_html:
        sections.append({"type": "content", "content": extra_notes_html})

    sections.append({
        "type": "links",
        "title": f"Live {region_label} Tracker",
        "links": [
            {"title": f"{region_label} Live {type_label} Tracker", "url": tracker_url},
            {"title": "BFILMY Overseas Box Office Hub", "url": f"{SITE_ORIGIN}/overseas/"},
            {"title": "India Live Box Office", "url": f"{SITE_ORIGIN}/live-boxoffice/"},
        ],
    })

    sig_payload = {
        "region": region_slug,
        "type": report_type,
        "date": target_date.isoformat(),
        "gross": round(totals["gross"], 0),
        "sold": totals["sold"],
        "shows": totals["shows"],
        "sec_gross": round((secondary_totals or {}).get("gross", 0), 0),
        "leader": leader["name"] if leader else "",
        "hero": hero_image,
    }
    sig = compute_signature(sig_payload)
    canonical = f"{SITE_ORIGIN}/article/{slug}"
    tags = [f"{region_label} Box Office", region_label, type_label, "Overseas Box Office"]
    if leader:
        tags.append(leader["name"])

    bo_fields: Dict[str, Any] = {
        "region": region_label,
        "reportDate": date_long,
        "trackedGross": total_str,
        "ticketsSold": fmt_int(totals["sold"]),
        "totalShows": fmt_int(totals["shows"]),
        "occupancy": f"{occ_val:.2f}%",
    }
    if secondary_totals and secondary_totals.get("gross", 0) > 0:
        bo_fields["canadaGross"] = fmt_currency(secondary_totals["gross"], secondary_currency)
        bo_fields["canadaTickets"] = fmt_int(secondary_totals["sold"])

    return {
        "seo": {
            "title": title,
            "metaTitle": title,
            "description": summary,
            "canonical": canonical,
            "focusKeyword": f"{region_label} {type_label} {date_long}",
            "keywords": tags + [f"{region_label} {type_label.lower()} {date_long}"],
            "newsKeywords": tags[:8],
            "robots": "index,follow,max-image-preview:large,max-snippet:-1,max-video-preview:-1",
            "schemaType": "NewsArticle",
        },
        "meta": {
            "slug": slug,
            "published": True,
            "featured": False,
            "trending": True,
            "editorPick": bool(leader),
            "breaking": False,
            "priority": 2,
            "language": "en",
            "region": region_slug.upper(),
            "category": cat_label,
            "subcategory": f"{region_label} {type_label}",
            "categories": [cat_label, "Overseas", region_label],
            "tags": tags,
            "breadcrumbs": ["Home", "Articles", region_label, short_title],
            "date": date_long,
            "isoDate": pub_iso,
            "updated": fmt_ist_label(now_ist),
            "updatedISO": upd_iso,
            "dataSignature": sig,
            "rawGross": round(totals["gross"], 2),
            "rawSold": totals["sold"],
            "reportDate": target_date.isoformat(),
        },
        "theme": {"accentColor": "#2563eb" if is_adv else "#dc2626", "themeColor": "#050816"},
        "hero": {
            "title": title,
            "shortTitle": short_title,
            "summary": summary,
            "excerpt": excerpt,
            "image": hero_image,
            "thumbnail": hero_image,
            "coverImage": hero_image,
            "heroPosition": "center center",
        },
        "author": {"name": "BFILMY Editorial Team", "slug": "bfilmy-editorial-team", "role": "Overseas Box Office & Trade Tracking"},
        "metrics": {"views": "0", "likes": "0", "shares": "0", "comments": 0, "engagement": "Live"},
        **({"movie": {"name": leader["name"], "releaseDate": leader_meta.get("releaseDate")}} if (leader and leader_meta and leader_meta.get("releaseDate")) else ({"movie": {"name": leader["name"]}} if leader else {})),
        "boxOffice": bo_fields,
        "sections": sections,
    }


def _aggregate_array_shows(
    data: Any,
    merge_lookup: MergeIndex,
    *,
    movie_idx: int,
    sold_idx: int,
    seats_idx: int,
    gross_idx: int,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    shows = data.get("shows") if isinstance(data, dict) else None
    grouped: Dict[str, Dict[str, Any]] = {}
    totals = {"gross": 0.0, "sold": 0, "seats": 0, "shows": 0}
    if not isinstance(shows, list):
        return [], totals
    for row in shows:
        if not isinstance(row, list) or len(row) <= max(movie_idx, sold_idx, seats_idx, gross_idx):
            continue
        cleaned = clean_overseas_movie_name(row[movie_idx])
        canon = merge_lookup.resolve_canon(cleaned) or cleaned
        gross = float(row[gross_idx] or 0)
        sold = int(row[sold_idx] or 0)
        seats = int(row[seats_idx] or 0)
        g = grouped.setdefault(canon, {"name": canon, "slug": slugify(canon), "gross": 0.0, "sold": 0, "seats": 0, "shows": 0})
        g["gross"] += gross
        g["sold"] += sold
        g["seats"] += seats
        g["shows"] += 1
        totals["gross"] += gross
        totals["sold"] += sold
        totals["seats"] += seats
        totals["shows"] += 1
    movies = sorted(grouped.values(), key=lambda x: (x["gross"], x["sold"]), reverse=True)
    return movies, totals


def _aggregate_canada_rows(data: Any, merge_lookup: MergeIndex) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    grouped: Dict[str, Dict[str, Any]] = {}
    totals = {"gross": 0.0, "sold": 0, "seats": 0, "shows": 0}
    if not isinstance(data, list):
        return [], totals
    for row in data:
        if not isinstance(row, dict):
            continue
        cleaned = clean_overseas_movie_name(row.get("movie") or "")
        if not cleaned:
            continue
        canon = merge_lookup.resolve_canon(cleaned) or cleaned
        gross = float(row.get("gross") or 0)
        sold = int(row.get("sold") or 0)
        seats = int(row.get("total") or 0)
        g = grouped.setdefault(canon, {"name": canon, "slug": slugify(canon), "gross": 0.0, "sold": 0, "seats": 0, "shows": 0})
        g["gross"] += gross
        g["sold"] += sold
        g["seats"] += seats
        g["shows"] += 1
        totals["gross"] += gross
        totals["sold"] += sold
        totals["seats"] += seats
        totals["shows"] += 1
    movies = sorted(grouped.values(), key=lambda x: (x["gross"], x["sold"]), reverse=True)
    return movies, totals


def _aggregate_srilankabo_detailed(data: Any, merge_lookup: MergeIndex) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    shows = data.get("shows") if isinstance(data, dict) else None
    grouped: Dict[str, Dict[str, Any]] = {}
    totals = {"gross": 0.0, "sold": 0, "seats": 0, "shows": 0}
    if not isinstance(shows, list):
        return [], totals
    for row in shows:
        if not isinstance(row, dict):
            continue
        cleaned = clean_overseas_movie_name(row.get("movie_name") or row.get("movie") or "")
        if not cleaned:
            continue
        canon = merge_lookup.resolve_canon(cleaned) or cleaned
        gross = float(row.get("gross") or 0)
        sold = int(row.get("sold") or 0)
        seats = int(row.get("seats") or row.get("total") or 0)
        g = grouped.setdefault(canon, {"name": canon, "slug": slugify(canon), "gross": 0.0, "sold": 0, "seats": 0, "shows": 0})
        g["gross"] += gross
        g["sold"] += sold
        g["seats"] += seats
        g["shows"] += 1
        totals["gross"] += gross
        totals["sold"] += sold
        totals["seats"] += seats
        totals["shows"] += 1
    movies = sorted(grouped.values(), key=lambda x: (x["gross"], x["sold"]), reverse=True)
    return movies, totals


def run_overseas_reports(
    *,
    regions: List[str],
    mode: str,
    target_daily_date: date,
    target_adv_date: date,
    now_ist: datetime,
    merge_lookup: MergeIndex,
    dry_run: bool,
    force: bool,
    generated_docs: List[Dict[str, Any]],
) -> None:
    def _ddmm(d: date) -> str:
        return f"{d.day:02d}-{d.month:02d}.json"

    # 1. North America (USA + Canada)
    if "north-america" in regions:
        for rtype, d_target, usa_folder, min_usd in [
            ("box-office", target_daily_date, "usa-boxoffice", 1_000.0),
            ("advance-bookings", target_adv_date, "usa-advance", 2_500.0),
        ]:
            if mode == "daily" and rtype != "box-office":
                continue
            if mode == "advance" and rtype != "advance-bookings":
                continue
            usa_url = f"https://usadata2026.pages.dev/{usa_folder}/{d_target.year}/{_ddmm(d_target)}"
            can_url = f"https://usboxoffice.pages.dev/Canada%20Data/{d_target.isoformat()}_json.json"
            usa_data = fetch_json(usa_url, timeout=12)
            can_data = fetch_json(can_url, timeout=12)
            usa_movies, usa_totals = _aggregate_array_shows(usa_data, merge_lookup, movie_idx=4, sold_idx=10, seats_idx=11, gross_idx=14)
            ca_movies, ca_totals = _aggregate_canada_rows(can_data, merge_lookup)
            if usa_totals["gross"] >= min_usd or ca_totals["gross"] >= 1_000.0:
                print(f"[DATA] North America ({rtype}) {d_target}: USA=${usa_totals['gross']:,.0f}, CA=CA${ca_totals['gross']:,.0f}")
                doc = _build_overseas_article(
                    region_label="North America",
                    region_slug="north-america",
                    report_type=rtype,
                    target_date=d_target,
                    movies=usa_movies,
                    totals=usa_totals,
                    currency="USD",
                    tracker_url=f"{SITE_ORIGIN}/usa/{'advance-bookings' if rtype == 'advance-bookings' else 'live-boxoffice'}/",
                    now_ist=now_ist,
                    merge_lookup=merge_lookup,
                    secondary_totals=ca_totals if ca_totals["gross"] > 0 else None,
                    secondary_currency="CAD",
                    secondary_movies=ca_movies if ca_totals["gross"] > 0 else None,
                )
                _, changed = write_article(doc, dry_run, force=force)
                if changed:
                    generated_docs.append(doc)
            else:
                print(f"[SKIP] North America {rtype} {d_target} below threshold (USA=${usa_totals['gross']:,.0f})")

    # 2. Malaysia (MYR)
    if "malaysia" in regions:
        for rtype, d_target, my_folder, min_rm in [
            ("box-office", target_daily_date, "my-boxoffice", 5_000.0),
            ("advance-bookings", target_adv_date, "my-advance", 5_000.0),
        ]:
            if mode == "daily" and rtype != "box-office":
                continue
            if mode == "advance" and rtype != "advance-bookings":
                continue
            my_url = f"https://malaysiaboxoffice2026.pages.dev/{my_folder}/{d_target.year}/{_ddmm(d_target)}"
            my_data = fetch_json(my_url, timeout=12)
            my_movies, my_totals = _aggregate_array_shows(my_data, merge_lookup, movie_idx=3, sold_idx=10, seats_idx=11, gross_idx=14)
            if my_totals["gross"] >= min_rm:
                print(f"[DATA] Malaysia ({rtype}) {d_target}: RM {my_totals['gross']:,.0f}")
                doc = _build_overseas_article(
                    region_label="Malaysia",
                    region_slug="malaysia",
                    report_type=rtype,
                    target_date=d_target,
                    movies=my_movies,
                    totals=my_totals,
                    currency="MYR",
                    tracker_url=f"{SITE_ORIGIN}/malaysia/{'advance-bookings' if rtype == 'advance-bookings' else 'live-boxoffice'}/",
                    now_ist=now_ist,
                    merge_lookup=merge_lookup,
                )
                _, changed = write_article(doc, dry_run, force=force)
                if changed:
                    generated_docs.append(doc)
            else:
                print(f"[SKIP] Malaysia {rtype} {d_target} below threshold (RM {my_totals['gross']:,.0f})")

    # 3. Nepal (N₹)
    if "nepal" in regions:
        for rtype, d_target, np_folder, min_npr in [
            ("box-office", target_daily_date, "Nepal%20Boxoffice", 50_000.0),
            ("advance-bookings", target_adv_date, "Nepal%20Advance", 50_000.0),
        ]:
            if mode == "daily" and rtype != "box-office":
                continue
            if mode == "advance" and rtype != "advance-bookings":
                continue
            np_url = f"https://srilankabo.pages.dev/{np_folder}/{d_target.year}/{d_target.isoformat()}_Detailed.json"
            np_data = fetch_json(np_url, timeout=12)
            np_movies, np_totals = _aggregate_srilankabo_detailed(np_data, merge_lookup)
            if np_totals["gross"] >= min_npr:
                print(f"[DATA] Nepal ({rtype}) {d_target}: N₹{np_totals['gross']:,.0f}")
                doc = _build_overseas_article(
                    region_label="Nepal",
                    region_slug="nepal",
                    report_type=rtype,
                    target_date=d_target,
                    movies=np_movies,
                    totals=np_totals,
                    currency="NPR",
                    tracker_url=f"{SITE_ORIGIN}/nepal/{'advance-bookings' if rtype == 'advance-bookings' else 'live-boxoffice'}/",
                    now_ist=now_ist,
                    merge_lookup=merge_lookup,
                )
                _, changed = write_article(doc, dry_run, force=force)
                if changed:
                    generated_docs.append(doc)
            else:
                print(f"[SKIP] Nepal {rtype} {d_target} below threshold (N₹{np_totals['gross']:,.0f})")

    # 4. Sri Lanka (LKR)
    if "sri-lanka" in regions:
        for rtype, d_target, sl_folder, min_lkr in [
            ("box-office", target_daily_date, "Sri%20Lanka%20Boxoffice", 50_000.0),
            ("advance-bookings", target_adv_date, "Sri%20Lanka%20Advance", 50_000.0),
        ]:
            if mode == "daily" and rtype != "box-office":
                continue
            if mode == "advance" and rtype != "advance-bookings":
                continue
            sl_url = f"https://srilankabo.pages.dev/{sl_folder}/{d_target.year}/{d_target.isoformat()}_Detailed.json"
            sl_data = fetch_json(sl_url, timeout=12)
            if not sl_data:
                print(f"[WARN] No Sri Lanka {rtype} data found for {d_target.isoformat()}")
                continue
            sl_movies, sl_totals = _aggregate_srilankabo_detailed(sl_data, merge_lookup)
            if sl_totals["gross"] >= min_lkr:
                print(f"[DATA] Sri Lanka ({rtype}) {d_target}: LKR {sl_totals['gross']:,.0f}")
                doc = _build_overseas_article(
                    region_label="Sri Lanka",
                    region_slug="sri-lanka",
                    report_type=rtype,
                    target_date=d_target,
                    movies=sl_movies,
                    totals=sl_totals,
                    currency="LKR",
                    tracker_url=f"{SITE_ORIGIN}/sri-lanka/{'advance-bookings' if rtype == 'advance-bookings' else 'live-boxoffice'}/",
                    now_ist=now_ist,
                    merge_lookup=merge_lookup,
                )
                _, changed = write_article(doc, dry_run, force=force)
                if changed:
                    generated_docs.append(doc)
            else:
                print(f"[SKIP] Sri Lanka {rtype} {d_target} below threshold (LKR {sl_totals['gross']:,.0f})")


def write_article(doc: Dict[str, Any], dry_run: bool, force: bool = False) -> Tuple[str, bool]:
    slug = doc["meta"]["slug"]
    year = str(doc["meta"]["isoDate"])[:4]
    if not re.match(r"^\d{4}$", year):
        year = str(datetime.now(IST).year)
    out_dir = year
    out_path = os.path.join(out_dir, f"{slug}.json")
    existing = load_existing_doc(out_path)
    new_sig = str((doc.get("meta") or {}).get("dataSignature") or "")
    is_adv = str((doc.get("meta") or {}).get("category") or "") == "Advance Bookings"
    new_gross = float((doc.get("meta") or {}).get("rawGross") or 0)
    new_sold = int((doc.get("meta") or {}).get("rawSold") or 0)

    if not force and new_sig and should_skip_unchanged(existing, new_sig, new_gross, new_sold, is_advance=is_adv):
        print(f"[SKIP-UNCHANGED] {out_path} (sig={new_sig})")
        return out_path, False

    if dry_run:
        print(f"[DRY-RUN] Would write {out_path} | {doc['hero']['title']}")
        return out_path, True
    os.makedirs(out_dir, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(doc, f, indent=2, ensure_ascii=False)
        f.write("\n")
    print(f"[WRITE] {out_path} | {doc['hero']['title']}")
    return out_path, True


def update_latest_index(new_docs: List[Dict[str, Any]], dry_run: bool) -> None:
    if not new_docs:
        print("[INDEX] No changed articles — articles/latest.json left untouched.")
        return
    existing: List[Dict[str, Any]] = []
    if os.path.exists(LATEST_INDEX_PATH):
        try:
            with open(LATEST_INDEX_PATH, "r", encoding="utf-8") as f:
                loaded = json.load(f)
            if isinstance(loaded, list):
                existing = loaded
            elif isinstance(loaded, dict) and isinstance(loaded.get("articles"), list):
                existing = loaded["articles"]
        except (OSError, json.JSONDecodeError):
            existing = []

    by_slug: Dict[str, Dict[str, Any]] = {}
    for item in existing:
        if isinstance(item, dict) and item.get("slug"):
            by_slug[str(item["slug"])] = item
    for doc in new_docs:
        entry = make_summary_entry(doc)
        dmeta = doc.get("meta") or {}
        mkey = dmeta.get("movieKey")
        rdate = dmeta.get("reportDate")
        if mkey and rdate and entry["slug"].endswith(f"-india-box-office-{fmt_date_slug(date.fromisoformat(str(rdate)))}"):
            stale = [
                sl for sl, it in by_slug.items()
                if sl != entry["slug"]
                and str(sl).startswith(f"{mkey}-")
                and str(sl).endswith(f"-india-box-office-{fmt_date_slug(date.fromisoformat(str(rdate)))}")
            ]
            for sl in stale:
                print(f"[OVERRIDE-CORRECTION] Replacing stale index entry {sl} -> {entry['slug']}")
                by_slug.pop(sl, None)
        by_slug[entry["slug"]] = entry

    def sort_key(item: Dict[str, Any]) -> str:
        raw = str(item.get("isoDate") or item.get("updatedISO") or "")
        return raw

    merged = sorted(by_slug.values(), key=sort_key, reverse=True)
    if dry_run:
        print(f"[DRY-RUN] Would update {LATEST_INDEX_PATH} ({len(merged)} total articles; +{len(new_docs)} upserted)")
        return
    os.makedirs(os.path.dirname(LATEST_INDEX_PATH), exist_ok=True)
    with open(LATEST_INDEX_PATH, "w", encoding="utf-8") as f:
        json.dump(merged, f, indent=2, ensure_ascii=False)
        f.write("\n")
    print(f"[INDEX] Updated {LATEST_INDEX_PATH} ({len(merged)} total articles)")


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate Google News-ready BFILMY box office articles")
    parser.add_argument("--mode", choices=["auto", "daily", "advance"], default="auto")
    parser.add_argument("--date", default="", help="Optional YYYY-MM-DD override (IST)")
    parser.add_argument("--upcoming-days", type=int, default=UPCOMING_SCAN_DAYS)
    parser.add_argument("--force", action="store_true", help="Ignore unchanged-data skip check")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--region", choices=["all", "india", "overseas", "north-america", "nepal", "malaysia", "sri-lanka"], default="all")
    args = parser.parse_args()

    now_ist = datetime.now(IST)
    today_ist = now_ist.date()
    if args.date:
        target_daily_date = date.fromisoformat(args.date)
    elif args.mode == "auto" and now_ist.hour < 15:
        target_daily_date = today_ist - timedelta(days=1)
    else:
        target_daily_date = today_ist

    if args.date:
        target_adv_date = target_daily_date + timedelta(days=1)
    elif args.mode == "auto" and now_ist.hour < 15:
        target_adv_date = today_ist
    else:
        target_adv_date = today_ist + timedelta(days=1)

    merged_raw = fetch_json(MERGED_MOVIES_URL, timeout=10)
    merge_lookup = build_merge_lookup(merged_raw)
    remote_overrides = fetch_json(MOVIE_OVERRIDES_URL, timeout=10)
    if isinstance(remote_overrides, dict):
        merge_movie_overrides(merge_lookup, remote_overrides)
        print(f"[OVERRIDES] Loaded {len(remote_overrides)} entries from {MOVIE_OVERRIDES_URL}")
    if os.path.exists(LOCAL_OVERRIDES_PATH):
        try:
            with open(LOCAL_OVERRIDES_PATH, "r", encoding="utf-8") as f:
                local_overrides = json.load(f)
            if isinstance(local_overrides, dict):
                merge_movie_overrides(merge_lookup, local_overrides)
                print(f"[OVERRIDES] Applied {len(local_overrides)} local entries from {LOCAL_OVERRIDES_PATH}")
        except (OSError, json.JSONDecodeError) as exc:
            print(f"[WARN] Could not read {LOCAL_OVERRIDES_PATH}: {exc}")
    generated_docs: List[Dict[str, Any]] = []

    if args.region in ("all", "india") and args.mode in ("auto", "daily"):
        daily_data, daily_url = load_summary_for_date("daily", target_daily_date, today_ist)
        if daily_data:
            print(f"[DATA] Loaded daily summary from {daily_url}")
            movies, totals = aggregate_movies(daily_data, merge_lookup)
            if totals["gross"] >= MIN_ROUNDUP_GROSS and movies:
                roundup_slug = f"all-india-box-office-report-{fmt_date_slug(target_daily_date)}"
                roundup_path = os.path.join(str(target_daily_date.year), f"{roundup_slug}.json")
                leader_api_meta = fetch_movie_metadata(movies[0]["slug"])
                leader_meta = resolve_effective_movie_meta(movies[0]["name"], leader_api_meta, merge_lookup)
                movies[0]["name"] = leader_meta["name"]
                hero_img = resolve_hero_image(movies[0]["slug"], leader_meta)
                roundup_doc = build_daily_roundup(
                    target_daily_date,
                    movies,
                    totals,
                    now_ist,
                    hero_img,
                    load_existing_iso_date(roundup_path),
                )
                _, _changed = write_article(roundup_doc, args.dry_run, force=args.force)
                if _changed:
                    generated_docs.append(roundup_doc)

                spotlights_written = 0
                day_cache: Dict[date, Optional[Dict[str, Any]]] = {target_daily_date: daily_data}
                for idx, mv in enumerate(movies[:MAX_SPOTLIGHTS_PER_DAY], 1):
                    if mv["gross"] < MIN_SPOTLIGHT_GROSS and mv["sold"] < MIN_SPOTLIGHT_SOLD:
                        continue
                    mv_raw_meta = leader_meta if idx == 1 else fetch_movie_metadata(mv["slug"])
                    mv_meta = resolve_effective_movie_meta(mv["name"], mv_raw_meta, merge_lookup)
                    mv["name"] = mv_meta["name"]
                    if mv_meta.get("_overrideSource", {}).get("releaseDate") == "merged":
                        print(f"[OVERRIDE] {mv['name']}: releaseDate={mv_meta.get('releaseDate')} (from movieoverrides.json)")
                    if mv_meta.get("_overrideSource", {}).get("premiereDate") == "merged":
                        print(f"[OVERRIDE] {mv['name']}: premiereDate={mv_meta.get('premiereDate')} (from movieoverrides.json)")
                    mv_img = resolve_hero_image(mv["slug"], mv_meta)
                    prem_str = normalize_iso_date(mv_meta.get("premiereDate"))
                    is_prem_day = bool(prem_str and target_daily_date.isoformat() == prem_str)
                    day_num = 0 if is_prem_day else compute_release_day(target_daily_date, mv_meta)
                    day_slug = "premieres" if is_prem_day else (f"day-{day_num}" if day_num else fmt_date_slug(target_daily_date))
                    sp_slug = f"{mv['slug']}-{day_slug}-india-box-office-{fmt_date_slug(target_daily_date)}"
                    sp_path = os.path.join(str(target_daily_date.year), f"{sp_slug}.json")
                    daywise_rows = fetch_movie_daywise_history(
                        mv["name"],
                        target_daily_date,
                        mv_meta,
                        merge_lookup,
                        today_ist,
                        current_day_summary=daily_data,
                        day_cache=day_cache,
                    )
                    if daywise_rows:
                        print(f"[DAYWISE] {mv['name']}: built {len(daywise_rows)}-day table (Total {fmt_inr_short(sum(r['gross'] for r in daywise_rows))})")
                    sp_doc = build_movie_spotlight(
                        mv,
                        target_daily_date,
                        now_ist,
                        mv_meta,
                        mv_img,
                        load_existing_iso_date(sp_path),
                        idx,
                        daywise_rows=daywise_rows,
                    )
                    _, _changed = write_article(sp_doc, args.dry_run, force=args.force)
                    if _changed:
                        generated_docs.append(sp_doc)
                    spotlights_written += 1
                print(f"[INFO] Daily articles generated: 1 roundup + {spotlights_written} spotlight(s)")
            else:
                print(f"[SKIP] Daily gross below threshold ({fmt_inr_short(totals['gross'])})")
        else:
            print(f"[WARN] No daily data found for {target_daily_date.isoformat()}")

    if args.region in ("all", "india") and args.mode in ("auto", "advance"):
        adv_data, adv_url = load_summary_for_date("advance", target_adv_date, today_ist)
        if adv_data:
            print(f"[DATA] Loaded advance summary from {adv_url}")
            adv_movies, adv_totals = aggregate_movies(adv_data, merge_lookup)
            if (adv_totals["gross"] >= MIN_ADVANCE_GROSS or adv_totals["sold"] >= MIN_ADVANCE_SOLD) and adv_movies:
                adv_slug = f"india-advance-bookings-report-{fmt_date_slug(target_adv_date)}"
                adv_path = os.path.join(str(now_ist.year), f"{adv_slug}.json")
                top_meta = fetch_movie_metadata(adv_movies[0]["slug"])
                adv_img = resolve_hero_image(adv_movies[0]["slug"], top_meta)
                adv_doc = build_advance_report(
                    target_adv_date,
                    adv_movies,
                    adv_totals,
                    now_ist,
                    adv_img,
                    load_existing_iso_date(adv_path),
                )
                _, _changed = write_article(adv_doc, args.dry_run, force=args.force)
                if _changed:
                    generated_docs.append(adv_doc)
            else:
                print(f"[SKIP] Advance pre-sales below threshold ({fmt_inr_short(adv_totals['gross'])})")
        else:
            print(f"[WARN] No advance data found for {target_adv_date.isoformat()}")

    if args.region in ("all", "india") and args.mode in ("auto", "advance") and args.upcoming_days > 0:
        upcoming_candidates: List[Tuple[int, date, Dict[str, Any]]] = []
        seen_movie_keys = set()
        for d_off in range(1, args.upcoming_days + 1):
            scan_date = today_ist + timedelta(days=d_off)
            if scan_date == target_adv_date:
                continue
            up_data, up_url = load_summary_for_date("advance", scan_date, today_ist)
            if not up_data:
                continue
            up_movies, _ = aggregate_movies(up_data, merge_lookup)
            for mv in up_movies:
                if mv["gross"] < MIN_UPCOMING_ADV_GROSS and mv["sold"] < MIN_UPCOMING_ADV_SOLD:
                    continue
                if mv["slug"] in seen_movie_keys:
                    continue
                seen_movie_keys.add(mv["slug"])
                upcoming_candidates.append((d_off, scan_date, mv))
                print(f"[UPCOMING] Found {mv['name']} for {scan_date.isoformat()} ({fmt_inr_short(mv['gross'])}) from {up_url}")
        upcoming_candidates.sort(key=lambda t: t[2]["gross"], reverse=True)
        for d_off, scan_date, mv in upcoming_candidates[:MAX_UPCOMING_SPOTLIGHTS]:
            mv_api_meta = fetch_movie_metadata(mv["slug"])
            mv_meta = resolve_effective_movie_meta(mv["name"], mv_api_meta, merge_lookup)
            mv["name"] = mv_meta["name"]
            mv_img = resolve_hero_image(mv["slug"], mv_meta)
            up_slug = f"{mv['slug']}-advance-booking-report-{fmt_date_slug(scan_date)}"
            up_path = os.path.join(str(now_ist.year), f"{up_slug}.json")
            up_doc = build_upcoming_advance_spotlight(
                mv, scan_date, now_ist, mv_meta, mv_img, load_existing_iso_date(up_path), d_off
            )
            _, _changed = write_article(up_doc, args.dry_run, force=args.force)
            if _changed:
                generated_docs.append(up_doc)

    overseas_regions = (
        ["north-america", "malaysia", "nepal", "sri-lanka"]
        if args.region in ("all", "overseas")
        else ([args.region] if args.region in ("north-america", "malaysia", "nepal", "sri-lanka") else [])
    )
    if overseas_regions:
        run_overseas_reports(
            regions=overseas_regions,
            mode=args.mode,
            target_daily_date=target_daily_date,
            target_adv_date=target_adv_date,
            now_ist=now_ist,
            merge_lookup=merge_lookup,
            dry_run=args.dry_run,
            force=args.force,
            generated_docs=generated_docs,
        )

    update_latest_index(generated_docs, args.dry_run)
    return 0


if __name__ == "__main__":
    sys.exit(main())
