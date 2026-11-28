"""Cross-check the slide decks against their sources.

For every deck it checks that
  1. each <section> slide has balanced <div> tags, and
  2. every line of code inside <pre class="lean ..."> occurs in the deck's Lean sources, and
     every SMT-LIB command inside <pre class="shell ..."> occurs in prerequisites/smt/.

Matching is on *code*, not layout:
  * comments are removed on both sides (Lean `--` and `/- -/`, SMT `;`), so slides may add,
    drop or shorten comments, including the `-- output` comments that show #eval results;
  * whitespace, including line breaks, is collapsed, so slides may re-wrap long lines;
  * a slide line passes if it is a substring of some source file after this normalisation;
  * lines containing `...` are deliberate placeholders and are skipped.

Usage (from anywhere):
    python prerequisites/tools/check_code.py            # all decks
    python prerequisites/tools/check_code.py graduate   # only decks whose path contains "graduate"

Exit status is 0 when no problems are found, 1 otherwise.
"""
import glob
import html
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PREREQ = os.path.dirname(HERE)                 # .../prerequisites
ROOT = os.path.dirname(PREREQ)                 # .../Formal Proof

PREREQ_LEAN = [os.path.join(PREREQ, "prereq-lean")]
INTRO_LEAN = [os.path.join(ROOT, "lecture", "lean-intro"), os.path.join(ROOT, "lecture", "extras")]
DECKS = {
    "prerequisites/slides/prereq.html": PREREQ_LEAN,
    "prerequisites/beginner/slides/lecture1.html": PREREQ_LEAN,
    "prerequisites/beginner/slides/lecture2.html": PREREQ_LEAN,
    "prerequisites/graduate/slides/lecture1.html": PREREQ_LEAN,
    "prerequisites/graduate/slides/lecture2.html": PREREQ_LEAN,
    "lecture/slides/lecture1.html": INTRO_LEAN,
    "lecture/slides/lecture2.html": INTRO_LEAN,
}
SMT_COMMAND = re.compile(r"^\s*\((set-|declare-|define-|assert|check-sat|get-|push|pop)")


def squash(s):
    return re.sub(r"\s+", " ", s).strip()


def strip_lean_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)          # block and doc comments
    return "\n".join(l.split("--")[0] for l in text.split("\n"))


def strip_smt_comments(text):
    return "\n".join(l.split(";")[0] for l in text.split("\n"))


def corpus(files, stripper):
    out = []
    for f in files:
        if os.sep + ".lake" + os.sep in f:
            continue
        with open(f, encoding="utf-8") as fh:
            out.append(squash(stripper(fh.read())))
    return out


def lean_corpus(dirs):
    files = [f for d in dirs for f in glob.glob(os.path.join(d, "**", "*.lean"), recursive=True)]
    return corpus(files, strip_lean_comments)


def found(snippet, docs):
    return any(snippet in d for d in docs)


def check_deck(rel, sources, smt):
    path = os.path.join(ROOT, rel)
    if not os.path.exists(path):
        print(f"[skip] {rel} (not found)")
        return 0
    src = lean_corpus(sources)
    text = open(path, encoding="utf-8").read()
    problems = checked = 0
    for i, sec in enumerate(re.findall(r"<section.*?</section>", text, re.S), 1):
        opened, closed = len(re.findall(r"<div\b", sec)), sec.count("</div>")
        if opened != closed:
            print(f"{rel} slide {i}: <div> opened {opened}, closed {closed}")
            problems += 1
        for cls, body in re.findall(r'<pre class="(lean[^"]*|shell[^"]*)">(.*?)</pre>', sec, re.S):
            body = html.unescape(body)
            # Some decks show SMT-LIB in Lean-highlighted blocks; classify by content, not class.
            is_smt = any(SMT_COMMAND.match(l) for l in body.split("\n"))
            if is_smt and cls.startswith("lean"):
                lines = strip_smt_comments(body).split("\n")
            elif is_smt:      # shell block: solver output is interleaved, keep only commands
                lines = strip_smt_comments("\n".join(l for l in body.split("\n") if SMT_COMMAND.match(l))).split("\n")
            elif cls.startswith("lean"):
                lines = strip_lean_comments(body).split("\n")
            else:             # shell block with no SMT commands: pseudo-code or program output
                lines = []
            kind, docs = ("SMT", smt) if is_smt else ("Lean", src)
            for line in lines:
                code = squash(line)
                if not code or "..." in code:
                    continue
                checked += 1
                if not found(code, docs):
                    print(f"{rel} slide {i}: {kind} code not in sources: {code}")
                    problems += 1
    slides = len(re.findall(r"<section", text))
    print(f"[{'ok' if problems == 0 else 'FAIL'}] {rel}: {slides} slides, {checked} code lines checked, {problems} problems")
    return problems


def main():
    sys.stdout.reconfigure(encoding="utf-8")   # Lean code contains Unicode; Windows consoles default to cp1252
    want = sys.argv[1] if len(sys.argv) > 1 else ""
    smt = corpus(glob.glob(os.path.join(PREREQ, "smt", "*.smt2")), strip_smt_comments)
    total = sum(check_deck(rel, srcs, smt) for rel, srcs in DECKS.items() if want in rel)
    print(f"total problems: {total}")
    sys.exit(1 if total else 0)


if __name__ == "__main__":
    main()
