# Formal Proof in the Age of AI: static website

The built course website: logic, proof and numbers, from first ideas to three research papers on AI and formal proof. It runs in three stages (Prerequisite → Undergraduate → Graduate), then the papers and a finale.

Open `index.html` in a browser, or serve this folder with any static host, such as GitHub Pages.

## Where it comes from

These pages are **generated**: don't edit them here. The sources, and the generator `web/build.py`, are in https://github.com/redbflying-crypto/FormalProof. To update this repository, rebuild there with `python web/build.py` and copy `site/` here.

## Speak aloud

The speak-aloud feature needs the local VoiceStudio TTS and the course server (`python web/serve.py` in the source repository). On a static host the menu explains that speech is unavailable. Everything else works without a server.

## Licences

The course material is under the MIT licence in `LICENSE`. The three paper PDFs in `papers/pdf/` belong to their authors and are distributed under their arXiv licences, which the MIT licence does not cover.
