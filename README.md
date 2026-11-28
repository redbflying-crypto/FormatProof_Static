# Formal Proof in the Age of AI: static website

The built course website: logic, proof and numbers, from first ideas to three research papers on AI and formal proof. It runs in three stages (Prerequisite → Undergraduate → Graduate), then the papers and a finale.

**▶ Live site: https://redbflying-crypto.github.io/FormatProof_Static/**

The files in this repository are the site's source HTML. Clicking one here shows its code, not the page. To see a page, open the live site, or swap `github.com/redbflying-crypto/FormatProof_Static/blob/main/` for `redbflying-crypto.github.io/FormatProof_Static/` in its address. You can also download the repository and open `index.html` in a browser.

## Where it comes from

These pages are **generated**: don't edit them here. The sources, and the generator `web/build.py`, are in https://github.com/redbflying-crypto/FormalProof. To update this repository, rebuild there with `python web/build.py` and copy `site/` here.

## Speak aloud

The speak-aloud feature needs the local VoiceStudio TTS and the course server (`python web/serve.py` in the source repository). On a static host the menu explains that speech is unavailable. Everything else works without a server.

## Licences

The course material is under the MIT licence in `LICENSE`. The three paper PDFs in `papers/pdf/` belong to their authors and are distributed under their arXiv licences, which the MIT licence does not cover.
