// Minimal slide engine + Lean syntax highlighter. No dependencies.
// Keys: → / Space / PgDn next · ← / PgUp previous · Home / End · F fullscreen · T theme · P print
(function () {
  "use strict";

  // ---------- Lean highlighting ----------
  const KW = new Set(("def theorem lemma example structure inductive where with match fun deriving namespace " +
    "end open variable import instance let have show from at if then else do return partial " +
    "termination_by decreasing_by abbrev class extends section universe calc in").split(" "));
  const TAC = new Set(("by intro intros exact apply rw rewrite simp simp_all omega decide cases induction " +
    "constructor rfl refine sorry obtain rcases rintro exists use left right contradiction assumption " +
    "trivial unfold linarith ring positivity norm_num exfalso specialize exact? simp? apply? only").split(" "));
  const TOKEN = /(\/-[\s\S]*?-\/)|(--[^\n]*)|("(?:[^"\\]|\\.)*")|(#[a-z]+)|([A-Za-z_α-ω][A-Za-z0-9_'.!?₀-₉]*)/g;

  function esc(s) {
    return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  }
  function highlight(src) {
    let out = "", last = 0, m;
    TOKEN.lastIndex = 0;
    while ((m = TOKEN.exec(src)) !== null) {
      out += esc(src.slice(last, m.index));
      const t = m[0];
      let cls = null;
      if (m[1] || m[2]) cls = "hl-cm";
      else if (m[3]) cls = "hl-str";
      else if (m[4]) cls = "hl-cmd";
      else if (KW.has(t)) cls = "hl-kw";
      else if (TAC.has(t)) cls = "hl-tac";
      else if (/^[A-Z]/.test(t)) cls = "hl-ty";
      out += cls ? '<span class="' + cls + '">' + esc(t) + "</span>" : esc(t);
      last = m.index + t.length;
    }
    return out + esc(src.slice(last));
  }

  // ---------- Deck ----------
  const stage = document.getElementById("stage");
  const slides = Array.from(document.querySelectorAll(".slide"));
  const title = document.body.dataset.title || document.title;
  let current = 0;
  let startTime = null;

  document.querySelectorAll("pre.lean, pre.shell").forEach(function (pre) {
    // Strip one leading newline so the HTML source can be indented naturally
    const raw = pre.textContent.replace(/^\n/, "").replace(/\s+$/, "");
    pre.innerHTML = pre.classList.contains("lean") ? highlight(raw) : esc(raw);
  });

  slides.forEach(function (s, i) {
    const f = document.createElement("div");
    f.className = "footer";
    const plan = s.dataset.min ? " · planned ≈ " + s.dataset.min + " min" : "";
    f.innerHTML = "<span>" + esc(title) + "</span><span><span class='timer'></span>" + plan +
      " · " + (i + 1) + " / " + slides.length + "</span>";
    s.appendChild(f);
  });

  const progress = document.createElement("div");
  progress.id = "progress";
  document.body.appendChild(progress);
  const help = document.createElement("div");
  help.id = "help";
  help.textContent = "← → navigate · F fullscreen · T theme · P print/PDF";
  document.body.appendChild(help);

  function fit() {
    const s = Math.min(window.innerWidth / 1320, window.innerHeight / 750);
    stage.style.transform = "translate(-50%, -50%) scale(" + s + ")";
  }
  function show(i) {
    current = Math.max(0, Math.min(slides.length - 1, i));
    slides.forEach(function (s, j) { s.classList.toggle("active", j === current); });
    progress.style.width = (100 * (current + 1) / slides.length) + "%";
    if (location.hash !== "#" + (current + 1)) history.replaceState(null, "", "#" + (current + 1));
    tick();
  }
  function tick() {
    const el = slides[current].querySelector(".timer");
    if (!el) return;
    if (startTime === null) { el.textContent = "elapsed 0:00"; return; }
    const sec = Math.floor((Date.now() - startTime) / 1000);
    el.textContent = "elapsed " + Math.floor(sec / 60) + ":" + String(sec % 60).padStart(2, "0");
  }
  function go(delta) {
    if (startTime === null) startTime = Date.now();
    show(current + delta);
  }

  document.addEventListener("keydown", function (e) {
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    switch (e.key) {
      case "ArrowRight": case "PageDown": case " ": go(1); e.preventDefault(); break;
      case "ArrowLeft": case "PageUp": go(-1); e.preventDefault(); break;
      case "Home": show(0); break;
      case "End": show(slides.length - 1); break;
      case "f": case "F":
        if (!document.fullscreenElement) document.documentElement.requestFullscreen().catch(function () {});
        else document.exitFullscreen();
        break;
      case "t": case "T": {
        const root = document.documentElement;
        const dark = root.dataset.theme ? root.dataset.theme === "dark"
          : window.matchMedia("(prefers-color-scheme: dark)").matches;
        root.dataset.theme = dark ? "light" : "dark";
        break;
      }
      case "p": case "P": window.print(); break;
    }
  });
  document.addEventListener("click", function (e) {
    if (e.target.closest("a, pre, code")) return;
    go(e.clientX > window.innerWidth / 3 ? 1 : -1);
  });

  window.addEventListener("resize", fit);
  setInterval(tick, 1000);
  fit();
  show((parseInt(location.hash.slice(1), 10) || 1) - 1);
})();
