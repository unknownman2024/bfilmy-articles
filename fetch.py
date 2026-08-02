import os
import json
import requests
from time import sleep

# URLs
ARTICLES_URL = "https://bfilmy.pages.dev/data/articles.json"
CONTENT_BASE = "https://bfilmy.pages.dev/content"

# Output directory
OUTPUT_DIR = "2026"

def main():
    # Create output directory if it doesn't exist
    os.makedirs(OUTPUT_DIR, exist_ok=True)

    # 1. Fetch the articles index
    print("Fetching articles list...")
    try:
        resp = requests.get(ARTICLES_URL)
        resp.raise_for_status()
        articles = resp.json()
    except Exception as e:
        print(f"Failed to fetch articles list: {e}")
        return

    print(f"Found {len(articles)} articles.")

    # 2. Process each article
    for idx, article in enumerate(articles, 1):
        slug = article.get("slug")
        if not slug:
            print(f"Skipping article #{idx} – missing slug")
            continue

        file_path = os.path.join(OUTPUT_DIR, f"{slug}.json")

        # Skip if already downloaded (optional)
        if os.path.exists(file_path):
            print(f"[{idx}/{len(articles)}] Skipping {slug} (already exists)")
            continue

        content_url = f"{CONTENT_BASE}/{slug}.json"
        print(f"[{idx}/{len(articles)}] Downloading {slug} ...")

        try:
            content_resp = requests.get(content_url)
            content_resp.raise_for_status()
            # Save the JSON content
            with open(file_path, "w", encoding="utf-8") as f:
                json.dump(content_resp.json(), f, indent=2, ensure_ascii=False)
            print(f"  -> Saved to {file_path}")
        except Exception as e:
            print(f"  !! Failed to download {slug}: {e}")

        # Be nice to the server – small delay between requests
        sleep(0.5)

    print("Done.")

if __name__ == "__main__":
    main()
