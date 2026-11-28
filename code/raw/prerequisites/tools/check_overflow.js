// Overflow checker for the slide decks (deck.js / deck.css, 1280 × 720 stage).
//
// How to run:
//   1. Open a deck in a browser, e.g. http://127.0.0.1:8766/graduate/slides/lecture1.html
//      (or the file directly). Make the window reasonably large.
//   2. Open the developer console (F12 → Console), paste this whole file, press Enter.
//   3. It prints "OK: N slides, no overflow" or a table of offending slides.
//
// What counts as overflow, measured in stage pixels (independent of the window size):
//   * any element whose bottom edge passes y = 686 (the footer line) or whose right edge
//     passes x = 1240 (the right margin), footer excluded;
//   * any <pre> code block or .goal result panel that needs a scrollbar (content wider or
//     taller than the box), which in a projected deck means hidden code.
// It shows each slide in turn, then returns to slide 1. Nothing is modified.
(() => {
  const STAGE_W = 1280, STAGE_H = 720, BOTTOM = STAGE_H - 34, RIGHT = STAGE_W - 40;
  const slides = [...document.querySelectorAll(".slide")];
  const show = (s) => { slides.forEach((t) => t.classList.remove("active")); s.classList.add("active"); };
  const problems = [];
  slides.forEach((s, i) => {
    show(s);
    const r = s.getBoundingClientRect();
    const k = r.width / STAGE_W;                       // the stage is CSS-scaled to the window
    let worst = 0, culprit = "";
    s.querySelectorAll("*").forEach((e) => {
      if (e.closest(".footer") || e.closest("aside")) return;
      const b = e.getBoundingClientRect();
      if (b.height === 0) return;
      const over = Math.max((b.bottom - r.top) / k - BOTTOM, (b.right - r.left) / k - RIGHT);
      if (over > worst) { worst = over; culprit = `${e.tagName.toLowerCase()}.${e.className}: ${(e.textContent || "").trim().slice(0, 50)}`; }
    });
    const scrolling = [...s.querySelectorAll("pre, .goal")]
      .filter((p) => p.scrollWidth > p.clientWidth + 1 || p.scrollHeight > p.clientHeight + 1)
      .map((p) => `${p.tagName.toLowerCase()} needs +${p.scrollWidth - p.clientWidth}w/+${p.scrollHeight - p.clientHeight}h px`);
    if (worst > 0.5 || scrolling.length) {
      problems.push({
        slide: i + 1,
        title: ((s.querySelector("h2, h1") || {}).textContent || "").trim().slice(0, 60),
        overflowPx: Math.round(worst),
        culprit,
        scrolling: scrolling.join("; "),
      });
    }
  });
  show(slides[0]);
  if (problems.length === 0) {
    console.log(`OK: ${slides.length} slides, no overflow`);
  } else {
    console.warn(`${problems.length} of ${slides.length} slides overflow`);
    console.table(problems);
  }
  return { slides: slides.length, problems };
})();
