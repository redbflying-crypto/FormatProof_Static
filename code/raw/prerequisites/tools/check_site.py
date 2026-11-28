"""Crawl the built course website (site/) and report anything broken.

Run from the project root after `python web/build.py`:

    python prerequisites/tools/check_site.py

Standard library only. It checks:
* every href/src in every page resolves to a file in site/ (external http(s) links are listed, not fetched);
* every #fragment that points into a page names an element id there. Lecture-page tab
  fragments (#guide, #slides, #notes, #code) and slide deep links (#slide-N) are handled specially;
* every #slide-N link names a slide that exists. Station links are also checked: the slide number
  must be the one whose title content.py names;
* every copied slide deck is byte-identical to its source;
* every page has the speak-aloud buttons and scripts.

Exit code 1 if anything is wrong.
"""
import hashlib
import html
import re
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

sys.stdout.reconfigure(encoding="utf-8")
ROOT = Path(__file__).resolve().parents[2]
SITE = ROOT / "site"
sys.path.insert(0, str(ROOT / "web"))
import content as C  # noqa: E402

TAB_IDS = {"guide", "slides", "notes", "code"}


class Collect(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.links = set(), []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "id" in a:
            self.ids.add(a["id"])
        for k in ("href", "src", "data", "data-src"):
            if a.get(k):
                self.links.append((tag, k, a[k]))


def deck_slides(path):
    s = path.read_text(encoding="utf-8")
    out = []
    for sec in re.split(r'<section class="slide', s)[1:]:
        m = re.search(r"<h[12][^>]*>(.*?)</h[12]>", sec, re.S)
        t = html.unescape(re.sub(r"<[^>]+>", " ", m.group(1))) if m else ""
        out.append(re.sub(r"\s+([,.:;!?)])", r"\1", " ".join(t.split())).lower())
    return out


def main():
    if not SITE.exists():
        sys.exit("site/ not found: run `python web/build.py` first")
    pages = {p: Collect() for p in SITE.rglob("*.html") if "/slides/" not in p.as_posix()}
    for p, c in pages.items():
        c.feed(p.read_text(encoding="utf-8"))
    problems, external, checked = [], set(), 0
    # every page offers speak-aloud: the two top-bar buttons and both scripts
    for p in pages:
        text = p.read_text(encoding="utf-8")
        for need in ('class="icon-btn speak-btn"', 'class="icon-btn speech-settings-btn"',
                     'assets/speak-lexicon.js"', 'assets/speak.js"', 'data-readable'):
            if need not in text:
                problems.append(f"{p.relative_to(SITE)}: missing {need}")
    slide_counts = {lid: len(deck_slides(SITE / "slides" / L["series"] / L["deck"])) for lid, L in C.LECTURES.items()}
    for p, c in pages.items():
        for tag, attr, url in c.links:
            if url.startswith(("http://", "https://")):
                external.add(url.split("#")[0])
                continue
            if url.startswith(("data:", "mailto:", "javascript:")):
                continue
            checked += 1
            parts = urlsplit(url)
            target = (p.parent / unquote(parts.path)).resolve() if parts.path else p
            if parts.path and not target.exists():
                problems.append(f"{p.relative_to(SITE)}: {attr}={url!r} -> missing file")
                continue
            frag = parts.fragment
            if not frag or target.suffix != ".html" or "/slides/" in target.as_posix():
                continue
            m = re.fullmatch(r"slide-(\d+)", frag)
            if m:
                lid = target.stem
                if lid not in slide_counts or not 1 <= int(m.group(1)) <= slide_counts[lid]:
                    problems.append(f"{p.relative_to(SITE)}: {url!r} names a slide that does not exist")
                continue
            if frag in TAB_IDS and target.parent.name == "lectures":
                continue
            ids = pages[target].ids if target in pages else set()
            if frag not in ids:
                problems.append(f"{p.relative_to(SITE)}: {url!r} -> no element with id {frag!r}")

    # station links point at the slide whose title content.py names
    stations = 0
    for T in C.THREADS:
        for lid, title, _ in T["stations"]:
            titles = deck_slides(SITE / "slides" / C.LECTURES[lid]["series"] / C.LECTURES[lid]["deck"])
            want = re.sub(r"\s+([,.:;!?)])", r"\1", " ".join(title.replace("’", "'").split())).lower()
            hits = [i + 1 for i, t in enumerate(titles) if t == want] or [i + 1 for i, t in enumerate(titles) if t.startswith(want)]
            stations += 1
            if len(hits) != 1:
                problems.append(f"station {lid}/{title!r} resolves to {hits}")

    # copied decks are byte-identical
    decks = 0
    for key, src in C.SERIES.items():
        for f in (ROOT / src).iterdir():
            decks += 1
            a = hashlib.sha256(f.read_bytes()).hexdigest()
            copy = SITE / "slides" / key / f.name
            if not copy.exists() or hashlib.sha256(copy.read_bytes()).hexdigest() != a:
                problems.append(f"deck file differs from source: {src}/{f.name}")

    print(f"{len(pages)} pages, {checked} internal links, {stations} stations, {decks} deck files checked; "
          f"{len(external)} external links (not fetched)")
    if problems:
        print(f"{len(problems)} problem(s):")
        for x in problems:
            print("  -", x)
        sys.exit(1)
    print("OK: no broken links, anchors, slide links or deck copies")


if __name__ == "__main__":
    main()
