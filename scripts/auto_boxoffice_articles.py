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


def normalize_alias_key(name: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", str(name or "").lower())


def build_merge_lookup(merged_map: Any) -> Dict[str, str]:
    lookup: Dict[str, str] = {}
    if not isinstance(merged_map, dict):
        return lookup
    for canonical, aliases in merged_map.items():
        canon = str(canonical or "").strip()
        if not canon:
            continue
        lookup[normalize_alias_key(canon)] = canon
        if isinstance(aliases, list):
            for alias in aliases:
                ak = normalize_alias_key(str(alias or ""))
                if ak:
                    lookup[ak] = canon
    return lookup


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


def aggregate_movies(summary: Dict[str, Any], merge_lookup: Dict[str, str]) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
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
        canon = merge_lookup.get(normalize_alias_key(base), base)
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
    candidates: List[str] = []
    if movie_slug and meta and isinstance(meta.get("images"), dict):
        land = meta["images"].get("landscape")
        if isinstance(land, dict) and land.get("file"):
            candidates.append(f"{IMAGE_META_BASE}/{movie_slug}/{land['file']}")
        poster = meta["images"].get("poster")
        if isinstance(poster, dict) and poster.get("file"):
            candidates.append(f"{IMAGE_META_BASE}/{movie_slug}/{poster['file']}")
    if movie_slug:
        candidates.append(f"{IMAGE_META_BASE}/{movie_slug}/landscape-poster.jpg")
        candidates.append(f"{IMAGE_META_BASE}/{movie_slug}/poster.jpg")
    seen = set()
    for url in candidates:
        if url in seen:
            continue
        seen.add(url)
        if url_is_live(url):
            return url
    return DEFAULT_BANNER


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
    merge_lookup: Dict[str, str],
) -> Dict[str, Any]:
    if not isinstance(summary, dict):
        return {"gross": 0.0, "sold": 0, "shows": 0, "totalSeats": 0}
    target_norm = normalize_alias_key(movie_canon)
    gross = 0.0
    sold = 0
    shows = 0
    seats = 0
    for raw_key, entry in (summary.get("movies") or {}).items():
        if not isinstance(entry, dict):
            continue
        base, _, _ = parse_movie_key(raw_key)
        canon = merge_lookup.get(normalize_alias_key(base), base)
        if normalize_alias_key(canon) != target_norm:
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
    merge_lookup: Dict[str, str],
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
    total_days = (report_date - rel_date).days + 1
    if total_days < 1 or total_days > 120:
        return []
    start_day = max(1, total_days - max_days + 1)
    dates_needed = [rel_date + timedelta(days=i - 1) for i in range(start_day, total_days + 1)]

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
    for day_idx, d in zip(range(start_day, total_days + 1), dates_needed):
        metrics = extract_movie_day_metrics(cache.get(d), movie_canon, merge_lookup)
        if metrics["gross"] <= 0 and metrics["shows"] <= 0 and d != report_date:
            continue
        rows.append({
            "day": day_idx,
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

    body_rows = "".join(
        f"<tr>"
        f"<td><strong>Day {r['day']}</strong> ({esc(r['dateShort'])})</td>"
        f'<td class="mono">{esc(fmt_inr_short(r["nett"]))}</td>'
        f'<td class="mono">{esc(fmt_int(r["shows"]))}</td>'
        f'<td class="mono"><strong>{esc(fmt_inr_short(r["gross"]))}</strong></td>'
        f"</tr>"
        for r in rows
    )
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
    total_gross_str = fmt_inr_short(totals["gross"])
    leader_line = f" led by {leader['name']} at {fmt_inr_short(leader['gross'])}" if leader else ""
    title = (
        f"India Box Office Report ({date_long}): {total_gross_str} Tracked{leader_line}"
        if leader
        else f"India Box Office Report ({date_long}): {total_gross_str} Tracked Across {totals['movieCount']} Titles"
    )
    if len(title) > 108:
        title = f"India Box Office ({date_long}): {leader['name']} Leads With {fmt_inr_short(leader['gross'])}"
    short_title = f"India BO: {fmt_inr_short(totals['gross'])}"
    summary = (
        f"Tracked Indian theatrical collections reached {total_gross_str} on {date_long} "
        f"with {fmt_int(totals['sold'])} tickets sold across {fmt_int(totals['shows'])} shows "
        f"({totals['occupancy']:.2f}% occupancy){leader_line}."
    )
    excerpt = (
        f"{total_gross_str} tracked gross • {fmt_int(totals['sold'])} tickets sold • "
        f"{totals['occupancy']:.2f}% occupancy • {totals['movieCount']} active titles."
    )
    tracker_url = f"{SITE_ORIGIN}/live-boxoffice/?date={date_iso_str}"

    movie_bullets = "".join(
        f"<li><strong>{i}. {esc(m['name'])}</strong>: {esc(fmt_inr_short(m['gross']))} gross · "
        f"{esc(fmt_int(m['sold']))} tickets · {esc(fmt_int(m['shows']))} shows · {m['occupancy']:.2f}% occ.</li>"
        for i, m in enumerate(top10, 1)
    )
    state_bullets = "".join(
        f"<li><strong>{esc(st)}</strong>: {esc(fmt_inr_short(vals['gross']))} · {esc(fmt_int(int(vals['sold'])))} tickets</li>"
        for st, vals in totals["topStates"][:6]
        if vals["gross"] > 0
    )
    chain_bullets = "".join(
        f"<li><strong>{esc(ch)}</strong>: {esc(fmt_inr_short(vals['gross']))} · {esc(fmt_int(int(vals['sold'])))} tickets · "
        f"{esc(fmt_int(int(vals['shows'])))} shows</li>"
        for ch, vals in totals["topChains"][:5]
        if vals["gross"] > 0
    )
    link_items = [{"title": f"Open Live India Box Office Tracker ({date_long})", "url": tracker_url}]
    for m in top10[:3]:
        link_items.append({"title": f"{m['name']} Full Box Office Tracker", "url": f"{SITE_ORIGIN}/movie/{m['slug']}"})

    bo_fields: Dict[str, Any] = {
        "reportDate": date_long,
        "trackedGross": total_gross_str,
        "ticketsSold": fmt_int(totals["sold"]),
        "totalShows": fmt_int(totals["shows"]),
        "overallOccupancy": f"{totals['occupancy']:.2f}%",
        "averageTicketPrice": f"₹{int(totals['atp'])}",
        "activeTitles": str(totals["movieCount"]),
        "fastFillingShows": fmt_int(totals["fastfilling"]),
        "housefullShows": fmt_int(totals["housefull"]),
        "dataUpdated": totals.get("lastUpdated") or fmt_ist_label(now_ist),
    }
    if leader:
        bo_fields["topMovie"] = f"{leader['name']} ({fmt_inr_short(leader['gross'])})"

    canonical = f"{SITE_ORIGIN}/article/{slug}"
    tags = [
        "India Box Office",
        "Daily Box Office Report",
        "Box Office Collection",
        date_long,
    ] + [m["name"] for m in top10[:5]]

    sections: List[Dict[str, Any]] = [
        {
            "type": "intro",
            "content": (
                f"<p>Indian theatres tracked <strong>{esc(total_gross_str)}</strong> in gross collections on "
                f"{esc(date_long)}, driven by <strong>{esc(fmt_int(totals['sold']))}</strong> ticket admissions "
                f"across <strong>{esc(fmt_int(totals['shows']))}</strong> shows nationwide.</p>"
                f"<p>Overall tracked occupancy stood at <strong>{totals['occupancy']:.2f}%</strong> with an "
                f"average ticket price of <strong>₹{int(totals['atp'])}</strong>"
                + (
                    f", as <strong>{esc(leader['name'])}</strong> led the chart with {esc(fmt_inr_short(leader['gross']))}."
                    if leader
                    else "."
                )
                + "</p>"
            ),
        },
        {"type": "heading", "title": f"Top 10 Movies on {date_long}"},
        {
            "type": "content",
            "content": (
                f"<ul>{movie_bullets}</ul>"
                "<p>Totals above merge all tracked formats and language versions for each title using BFILMY's live circuit feed.</p>"
            ),
        },
    ]
    if state_bullets:
        sections.extend([
            {"type": "heading", "title": "Top Performing States"},
            {"type": "content", "content": f"<ul>{state_bullets}</ul>"},
        ])
    if chain_bullets:
        sections.extend([
            {"type": "heading", "title": "Exhibition Chain Breakdown"},
            {"type": "content", "content": f"<ul>{chain_bullets}</ul>"},
        ])
    sections.extend([
        {
            "type": "quote",
            "content": (
                f"{total_gross_str} tracked gross on {date_long} from {fmt_int(totals['sold'])} tickets sold "
                f"across {fmt_int(totals['shows'])} shows ({totals['occupancy']:.2f}% occupancy)."
            ),
        },
        {"type": "links", "title": "Live Trackers & Related Pages", "links": link_items},
    ])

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
        "author": {
            "name": "BFILMY Editorial Team",
            "slug": "bfilmy-editorial-team",
            "role": "Trade Analysis & Box Office Tracking",
        },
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
    day_num = compute_release_day(report_date, meta)
    day_tag = f"Day {day_num}" if day_num else date_long
    day_slug = f"day-{day_num}" if day_num else fmt_date_slug(report_date)
    slug = f"{movie['slug']}-{day_slug}-india-box-office-{fmt_date_slug(report_date)}"
    gross_str = fmt_inr_short(movie["gross"])
    pub_iso = existing_iso or now_ist.isoformat(timespec="seconds")
    upd_iso = now_ist.isoformat(timespec="seconds")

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
    summary = (
        f"{movie['name']} recorded {gross_str} in tracked India gross on {date_long}"
        + (f" (Day {day_num})" if day_num else "")
        + f", selling {fmt_int(movie['sold'])} tickets across {fmt_int(movie['shows'])} shows "
        f"at {movie['occupancy']:.2f}% occupancy."
    )
    excerpt = (
        f"{gross_str} tracked gross • {fmt_int(movie['sold'])} tickets sold • "
        f"{movie['occupancy']:.2f}% occupancy • #{rank} on India charts."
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
        "trackedGross": gross_str,
        "ticketsSold": fmt_int(movie["sold"]),
        "totalShows": fmt_int(movie["shows"]),
        "occupancy": f"{movie['occupancy']:.2f}%",
        "averageTicketPrice": f"₹{int(movie['atp'])}",
        "fastFillingShows": fmt_int(movie["fastfilling"]),
        "housefullShows": fmt_int(movie["housefull"]),
        "chartRank": f"#{rank} India",
    }
    if day_num:
        bo_fields["releaseDay"] = f"Day {day_num}"
    if daywise_rows:
        _, dw_totals = render_daywise_table_html(daywise_rows)
        bo_fields["totalTrackedIndiaGross"] = fmt_inr_short(dw_totals["totalGross"])
        bo_fields["totalTrackedIndiaNettEst"] = fmt_inr_short(dw_totals["totalNett"])
        bo_fields["totalTrackedShows"] = fmt_int(dw_totals["totalShows"])
        bo_fields["dayWise"] = {
            f"day{r['day']} ({r['dateShort']})": f"Nett {fmt_inr_short(r['nett'])} | {fmt_int(r['shows'])} shows | Gross {fmt_inr_short(r['gross'])}"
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
        if meta.get("genres"):
            movie_meta_obj["genres"] = meta["genres"]
        if meta.get("duration"):
            movie_meta_obj["runtime"] = meta["duration"]
        if meta.get("releaseDate"):
            movie_meta_obj["releaseDate"] = meta["releaseDate"]
        if meta.get("rating"):
            movie_meta_obj["certification"] = meta["rating"]

    sections: List[Dict[str, Any]] = [
        {
            "type": "intro",
            "content": (
                f"<p><strong>{esc(movie['name'])}</strong> ranked <strong>#{rank}</strong> on BFILMY's tracked "
                f"India box office chart on {esc(date_long)}"
                + (f" (Day {day_num})" if day_num else "")
                + f", posting <strong>{esc(gross_str)}</strong> in gross collections.</p>"
                f"<p>The film sold <strong>{esc(fmt_int(movie['sold']))}</strong> tickets across "
                f"<strong>{esc(fmt_int(movie['shows']))}</strong> shows with an overall occupancy of "
                f"<strong>{movie['occupancy']:.2f}%</strong>, including {esc(fmt_int(movie['fastfilling']))} "
                f"fast-filling and {esc(fmt_int(movie['housefull']))} housefull shows.</p>"
            ),
        },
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
                (f"<p><strong>By Language</strong></p><ul>{lang_bullets}</ul>" if lang_bullets else "")
                + (f"<p><strong>By Format</strong></p><ul>{fmt_bullets}</ul>" if fmt_bullets else "")
            ),
        },
    ]
    if state_bullets:
        sections.extend([
            {"type": "heading", "title": "Leading States & Circuits"},
            {"type": "content", "content": f"<ul>{state_bullets}</ul>"},
        ])
    if city_bullets:
        sections.extend([
            {"type": "heading", "title": "Top Cities"},
            {"type": "content", "content": f"<ul>{city_bullets}</ul>"},
        ])
    if chain_bullets:
        sections.extend([
            {"type": "heading", "title": "Multiplex & Chain Performance"},
            {"type": "content", "content": f"<ul>{chain_bullets}</ul>"},
        ])
    sections.extend([
        {
            "type": "quote",
            "content": (
                f"{movie['name']}: {gross_str} tracked gross • {fmt_int(movie['sold'])} tickets sold • "
                f"{movie['occupancy']:.2f}% occupancy across {fmt_int(movie['shows'])} shows on {date_long}."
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
                f"{movie['name']} occupancy",
                "India box office today",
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
            "editorPick": rank == 1,
            "breaking": rank == 1,
            "priority": 1 if rank == 1 else 2,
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


def write_article(doc: Dict[str, Any], dry_run: bool) -> str:
    slug = doc["meta"]["slug"]
    year = str(doc["meta"]["isoDate"])[:4]
    if not re.match(r"^\d{4}$", year):
        year = str(datetime.now(IST).year)
    out_dir = year
    out_path = os.path.join(out_dir, f"{slug}.json")
    if dry_run:
        print(f"[DRY-RUN] Would write {out_path} | {doc['hero']['title']}")
        return out_path
    os.makedirs(out_dir, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(doc, f, indent=2, ensure_ascii=False)
        f.write("\n")
    print(f"[WRITE] {out_path} | {doc['hero']['title']}")
    return out_path


def update_latest_index(new_docs: List[Dict[str, Any]], dry_run: bool) -> None:
    if not new_docs:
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
    parser.add_argument("--dry-run", action="store_true")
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
    generated_docs: List[Dict[str, Any]] = []

    if args.mode in ("auto", "daily"):
        daily_data, daily_url = load_summary_for_date("daily", target_daily_date, today_ist)
        if daily_data:
            print(f"[DATA] Loaded daily summary from {daily_url}")
            movies, totals = aggregate_movies(daily_data, merge_lookup)
            if totals["gross"] >= MIN_ROUNDUP_GROSS and movies:
                roundup_slug = f"all-india-box-office-report-{fmt_date_slug(target_daily_date)}"
                roundup_path = os.path.join(str(target_daily_date.year), f"{roundup_slug}.json")
                leader_meta = fetch_movie_metadata(movies[0]["slug"])
                hero_img = resolve_hero_image(movies[0]["slug"], leader_meta)
                roundup_doc = build_daily_roundup(
                    target_daily_date,
                    movies,
                    totals,
                    now_ist,
                    hero_img,
                    load_existing_iso_date(roundup_path),
                )
                write_article(roundup_doc, args.dry_run)
                generated_docs.append(roundup_doc)

                spotlights_written = 0
                day_cache: Dict[date, Optional[Dict[str, Any]]] = {target_daily_date: daily_data}
                for idx, mv in enumerate(movies[:MAX_SPOTLIGHTS_PER_DAY], 1):
                    if mv["gross"] < MIN_SPOTLIGHT_GROSS and mv["sold"] < MIN_SPOTLIGHT_SOLD:
                        continue
                    mv_meta = leader_meta if idx == 1 else fetch_movie_metadata(mv["slug"])
                    mv_img = resolve_hero_image(mv["slug"], mv_meta)
                    day_num = compute_release_day(target_daily_date, mv_meta)
                    day_slug = f"day-{day_num}" if day_num else fmt_date_slug(target_daily_date)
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
                    write_article(sp_doc, args.dry_run)
                    generated_docs.append(sp_doc)
                    spotlights_written += 1
                print(f"[INFO] Daily articles generated: 1 roundup + {spotlights_written} spotlight(s)")
            else:
                print(f"[SKIP] Daily gross below threshold ({fmt_inr_short(totals['gross'])})")
        else:
            print(f"[WARN] No daily data found for {target_daily_date.isoformat()}")

    if args.mode in ("auto", "advance"):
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
                write_article(adv_doc, args.dry_run)
                generated_docs.append(adv_doc)
            else:
                print(f"[SKIP] Advance pre-sales below threshold ({fmt_inr_short(adv_totals['gross'])})")
        else:
            print(f"[WARN] No advance data found for {target_adv_date.isoformat()}")

    if args.mode in ("auto", "advance") and args.upcoming_days > 0:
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
            mv_meta = fetch_movie_metadata(mv["slug"])
            mv_img = resolve_hero_image(mv["slug"], mv_meta)
            up_slug = f"{mv['slug']}-advance-booking-report-{fmt_date_slug(scan_date)}"
            up_path = os.path.join(str(now_ist.year), f"{up_slug}.json")
            up_doc = build_upcoming_advance_spotlight(
                mv, scan_date, now_ist, mv_meta, mv_img, load_existing_iso_date(up_path), d_off
            )
            write_article(up_doc, args.dry_run)
            generated_docs.append(up_doc)

    update_latest_index(generated_docs, args.dry_run)
    return 0


if __name__ == "__main__":
    sys.exit(main())
