// Formal Proof in the Age of AI: site behaviour. No dependencies; works from file:// too.
(function () {
  "use strict";
  var ROOT = document.body.dataset.root || "";
  var PAGE = document.body.dataset.page || "";
  var COURSE = window.COURSE || { path: [], lectures: {}, threads: [], stages: [] };

  // ------------------------------------------------------------ storage (never required)
  function load(key, fallback) {
    try { var v = localStorage.getItem(key); return v ? JSON.parse(v) : fallback; } catch (e) { return fallback; }
  }
  function save(key, value) {
    try { localStorage.setItem(key, JSON.stringify(value)); } catch (e) { /* private mode: progress lasts this visit */ }
  }
  var progress = load("fp-progress", { done: {}, gates: {} });
  progress.done = progress.done || {};
  progress.gates = progress.gates || {};

  // ------------------------------------------------------------ theme
  function effectiveDark() {
    var t = document.documentElement.dataset.theme;
    if (t) return t === "dark";
    return window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches;
  }
  var themeBtn = document.querySelector(".theme-btn");
  if (themeBtn) themeBtn.addEventListener("click", function () {
    var next = effectiveDark() ? "light" : "dark";
    document.documentElement.dataset.theme = next;
    try { localStorage.setItem("fp-theme", next); } catch (e) { }
  });

  // ------------------------------------------------------------ navigation drawer
  var menuBtn = document.querySelector(".menu-btn"), scrim = document.querySelector(".scrim");
  function setNav(open) {
    document.body.classList.toggle("nav-open", open);
    if (menuBtn) menuBtn.setAttribute("aria-expanded", String(open));
    if (scrim) scrim.hidden = !open;
  }
  if (menuBtn) menuBtn.addEventListener("click", function () { setNav(!document.body.classList.contains("nav-open")); });
  if (scrim) scrim.addEventListener("click", function () { setNav(false); });

  // ------------------------------------------------------------ progress, ticks and thread meters
  function render() {
    document.querySelectorAll("[data-lecture]").forEach(function (el) {
      var on = !!progress.done[el.dataset.lecture];
      el.classList.toggle("is-done", on);
      el.classList.toggle("visited", on);
      var t = el.querySelector(".tick");
      if (t) t.classList.toggle("on", on);
    });
    document.querySelectorAll(".rail-stage li[data-lecture]").forEach(function (li) {
      li.classList.toggle("is-done", !!progress.done[li.dataset.lecture]);
    });
    document.querySelectorAll("[data-done]").forEach(function (b) {
      b.setAttribute("aria-pressed", String(!!progress.done[b.dataset.done]));
    });
    document.querySelectorAll("[data-gate]").forEach(function (b) {
      var on = !!progress.gates[b.dataset.gate];
      b.classList.toggle("on", on);
      b.textContent = on ? "Stage done ✓ (click to undo)" : "I can say all of these: mark the stage done";
    });
    document.querySelectorAll(".nav-gate").forEach(function (a) {
      var m = (a.getAttribute("href") || "").match(/([a-z]+)-checkpoint\.html$/);
      a.classList.toggle("on", !!(m && progress.gates[m[1]]));
    });
    COURSE.threads.forEach(function (T) {
      var total = T.stations.length, got = 0;
      T.stations.forEach(function (l) { if (progress.done[l]) got++; });
      document.querySelectorAll('.meter[data-thread="' + T.id + '"]').forEach(function (m) {
        m.querySelector(".meter-fill").style.width = (100 * got / total).toFixed(1) + "%";
        m.querySelector(".meter-count").textContent = got + "/" + total;
        m.classList.toggle("aha-on", !!progress.done[T.aha]);
      });
    });
    var cont = document.getElementById("continue");
    if (cont) {
      var next = COURSE.path.filter(function (l) { return !progress.done[l]; })[0];
      var any = COURSE.path.some(function (l) { return progress.done[l]; });
      if (!any) { cont.textContent = "Start at the beginning"; cont.href = ROOT + "stages/prerequisite.html"; }
      else if (next) { var L = COURSE.lectures[next]; cont.textContent = "Continue: " + L.code + " · " + L.title; cont.href = ROOT + "lectures/" + next + ".html"; }
      else { cont.textContent = "On to the papers and the finale"; cont.href = ROOT + "papers/index.html"; }
    }
  }
  document.querySelectorAll("[data-done]").forEach(function (b) {
    b.addEventListener("click", function () {
      var id = b.dataset.done;
      if (progress.done[id]) delete progress.done[id]; else progress.done[id] = Date.now();
      save("fp-progress", progress);
      render();
    });
  });
  document.querySelectorAll("[data-gate]").forEach(function (b) {
    b.addEventListener("click", function () {
      var id = b.dataset.gate;
      if (progress.gates[id]) delete progress.gates[id]; else progress.gates[id] = Date.now();
      save("fp-progress", progress);
      render();
    });
  });
  render();

  // ------------------------------------------------------------ predictions are remembered (for the student only)
  document.querySelectorAll("textarea[data-guess]").forEach(function (t) {
    var key = "fp-guess:" + t.dataset.guess;
    try { t.value = localStorage.getItem(key) || ""; } catch (e) { }
    t.addEventListener("input", function () { try { localStorage.setItem(key, t.value); } catch (e) { } });
  });

  // ------------------------------------------------------------ lecture tabs and slide deep links
  var tabs = Array.prototype.slice.call(document.querySelectorAll('.tabs [role="tab"]'));
  var frame = document.querySelector(".deck-frame iframe");
  var jump = document.querySelector("[data-deck-jump]");
  var openLink = document.querySelector("[data-deck-open]");
  function deckAt(n) {
    if (!frame) return;
    var base = frame.dataset.src;
    var url = base + "#" + (n || 1);
    if (frame.getAttribute("src") && frame.getAttribute("src") !== "about:blank") {
      // the deck reads its slide number on load, so reload it at the new slide
      frame.setAttribute("src", "about:blank");
      setTimeout(function () { frame.setAttribute("src", url); }, 30);
    } else frame.setAttribute("src", url);
    if (jump) jump.value = String(n || 1);
    if (openLink) openLink.href = url;
  }
  function selectTab(id, opts) {
    if (!tabs.length) return;
    tabs.forEach(function (t) {
      var on = t.getAttribute("aria-controls") === id;
      t.setAttribute("aria-selected", String(on));
      t.tabIndex = on ? 0 : -1;
      var p = document.getElementById(t.getAttribute("aria-controls"));
      if (p) p.hidden = !on;
    });
    if (id === "slides" && frame && !frame.getAttribute("src")) deckAt(1);
    if (!(opts && opts.keepHash)) history.replaceState(null, "", "#" + id);
  }
  function route() {
    if (!tabs.length) return;
    var h = decodeURIComponent(location.hash.slice(1));
    var m = h.match(/^slide-(\d+)$/);
    if (m) { selectTab("slides", { keepHash: true }); deckAt(parseInt(m[1], 10)); scrollToTabs(); return; }
    if (["guide", "slides", "notes", "code"].indexOf(h) >= 0) { selectTab(h, { keepHash: true }); return; }
    var el = h && document.getElementById(h);
    if (el) {
      var panel = el.closest('[role="tabpanel"]');
      if (panel) selectTab(panel.id, { keepHash: true });
      setTimeout(function () { el.scrollIntoView(); }, 0);
      return;
    }
    selectTab("guide", { keepHash: true });
  }
  function scrollToTabs() {
    // the tab bar is sticky, so measure the (non-sticky) panel and leave room for the top bar and tabs
    var p = document.getElementById("slides"), t = document.querySelector(".tabs");
    if (p) setTimeout(function () {
      var off = 60 + (t ? t.offsetHeight : 0) + 12;
      window.scrollTo({ top: Math.max(0, p.getBoundingClientRect().top + window.scrollY - off) });
    }, 0);
  }
  tabs.forEach(function (t, i) {
    t.addEventListener("click", function () { selectTab(t.getAttribute("aria-controls")); });
    t.addEventListener("keydown", function (e) {
      if (e.key !== "ArrowRight" && e.key !== "ArrowLeft") return;
      var k = (i + (e.key === "ArrowRight" ? 1 : tabs.length - 1)) % tabs.length;
      tabs[k].focus(); selectTab(tabs[k].getAttribute("aria-controls"));
    });
  });
  if (tabs.length) { window.addEventListener("hashchange", route); route(); }
  if (jump) jump.addEventListener("change", function () { deckAt(parseInt(jump.value, 10)); });
  var present = document.querySelector("[data-present]");
  if (present && frame) present.addEventListener("click", function () {
    if (!frame.getAttribute("src")) deckAt(1);
    var box = frame.parentElement;
    var req = box.requestFullscreen || box.webkitRequestFullscreen;
    if (req) req.call(box);
    try { frame.contentWindow.focus(); } catch (e) { }
  });
  if (frame) frame.addEventListener("load", function () { try { frame.contentWindow.focus(); } catch (e) { } });

  // ------------------------------------------------------------ syntax highlighting (Lean rules shared with deck.js)
  var KW = new Set(("def theorem lemma example structure inductive where with match fun deriving namespace " +
    "end open variable import instance let have show from at if then else do return partial " +
    "termination_by decreasing_by abbrev class extends section universe calc in").split(" "));
  var TAC = new Set(("by intro intros exact apply rw rewrite simp simp_all omega decide cases induction " +
    "constructor rfl refine sorry obtain rcases rintro exists use left right contradiction assumption " +
    "trivial unfold linarith ring positivity norm_num exfalso specialize exact? simp? apply? only native_decide").split(" "));
  var LEAN = /(\/-[\s\S]*?-\/)|(--[^\n]*)|("(?:[^"\\]|\\.)*")|(#[a-z_]+)|([A-Za-z_α-ω][A-Za-z0-9_'.!?₀-₉]*)/g;
  var SMT_KW = new Set("declare-const declare-fun declare-sort define-fun define-sort assert check-sat get-model get-unsat-core push pop set-option set-logic forall exists and or not => = ite let echo exit".split(" "));
  var SMT = /(;[^\n]*)|("(?:[^"\\]|\\.)*")|(:[A-Za-z-]+)|([A-Za-z_=>!<][A-Za-z0-9_\-=>!.<]*)/g;
  var PY_KW = new Set("def class return if elif else for while in not and or import from as with try except finally raise lambda yield True False None is pass break continue global print const let var function new typeof".split(" "));
  var PY = /(#[^\n]*|\/\/[^\n]*)|("""[\s\S]*?"""|'''[\s\S]*?'''|"(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*'|`(?:[^`\\]|\\.)*`)|([A-Za-z_][A-Za-z0-9_]*)/g;
  function esc(s) { return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;"); }
  function hl(src, lang) {
    var re = lang === "lean" ? LEAN : lang === "smt" ? SMT : PY;
    var out = "", last = 0, m;
    re.lastIndex = 0;
    while ((m = re.exec(src)) !== null) {
      out += esc(src.slice(last, m.index));
      var t = m[0], cls = null;
      if (lang === "lean") {
        if (m[1] || m[2]) cls = "hl-cm"; else if (m[3]) cls = "hl-str"; else if (m[4]) cls = "hl-cmd";
        else if (KW.has(t)) cls = "hl-kw"; else if (TAC.has(t)) cls = "hl-tac"; else if (/^[A-Z]/.test(t)) cls = "hl-ty";
      } else if (lang === "smt") {
        if (m[1]) cls = "hl-cm"; else if (m[2]) cls = "hl-str"; else if (m[3]) cls = "hl-cmd";
        else if (SMT_KW.has(t)) cls = "hl-kw"; else if (/^[A-Z]/.test(t)) cls = "hl-ty";
      } else {
        if (m[1]) cls = "hl-cm"; else if (m[2]) cls = "hl-str"; else if (PY_KW.has(t)) cls = "hl-kw"; else if (/^[A-Z]/.test(t)) cls = "hl-ty";
      }
      out += cls ? '<span class="' + cls + '">' + esc(t) + "</span>" : esc(t);
      last = m.index + t.length;
    }
    return out + esc(src.slice(last));
  }
  document.querySelectorAll("pre.code > code").forEach(function (c) {
    var m = (c.className || "").match(/language-([\w+-]+)/);
    var lang = m ? m[1] : "";
    if (lang === "smt2" || lang === "smtlib") lang = "smt";
    if (lang === "python" || lang === "py" || lang === "js" || lang === "javascript" || lang === "toml") lang = "py";
    if (lang === "lean" || lang === "lean4") lang = "lean";
    if (lang !== "lean" && lang !== "smt" && lang !== "py") {
      if (lang === "" && /^\s*\(/.test(c.textContent)) lang = "smt"; else if (lang === "") return; else return;
    }
    c.innerHTML = hl(c.textContent, lang);
  });
  document.querySelectorAll("pre.code.numbered").forEach(function (pre) {
    var n = pre.textContent.split("\n").length, nums = [];
    for (var i = 1; i <= n; i++) nums.push(i);
    var wrap = document.createElement("div");
    wrap.className = "code-view";
    var g = document.createElement("div");
    g.className = "gutter"; g.setAttribute("aria-hidden", "true"); g.textContent = nums.join("\n");
    pre.parentNode.insertBefore(wrap, pre);
    wrap.appendChild(g); wrap.appendChild(pre);
  });
  var copy = document.querySelector("[data-copy]");
  if (copy) copy.addEventListener("click", function () {
    var text = document.querySelector("pre.code.numbered").textContent;
    function ok() { copy.textContent = "Copied ✓"; setTimeout(function () { copy.textContent = "Copy"; }, 1600); }
    function fallback() {
      var ta = document.createElement("textarea"); ta.value = text; document.body.appendChild(ta); ta.select();
      try { document.execCommand("copy"); ok(); } catch (e) { } document.body.removeChild(ta);
    }
    if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(text).then(ok, fallback); else fallback();
  });

  // ------------------------------------------------------------ concept filter
  document.querySelectorAll("[data-filter]").forEach(function (b) {
    b.addEventListener("click", function () {
      var f = b.dataset.filter;
      document.querySelectorAll("[data-filter]").forEach(function (x) { x.classList.toggle("on", x === b); });
      document.querySelectorAll(".concept").forEach(function (c) {
        c.classList.toggle("hidden", f !== "all" && !c.classList.contains("t-" + f));
      });
    });
  });

  // ------------------------------------------------------------ the Aha star pops when it scrolls into view
  if ("IntersectionObserver" in window) {
    var io = new IntersectionObserver(function (entries) {
      entries.forEach(function (e) { if (e.isIntersecting) { e.target.classList.add("in-view"); io.unobserve(e.target); } });
    }, { threshold: .4 });
    document.querySelectorAll(".aha").forEach(function (a) { io.observe(a); });
  }

  // ------------------------------------------------------------ table of contents highlight
  var tocLinks = Array.prototype.slice.call(document.querySelectorAll(".toc a, .notes-toc a"));
  if (tocLinks.length && "IntersectionObserver" in window) {
    var byId = {};
    tocLinks.forEach(function (a) { byId[a.getAttribute("href").slice(1)] = a; });
    var tio = new IntersectionObserver(function (entries) {
      entries.forEach(function (e) {
        if (e.isIntersecting && byId[e.target.id]) {
          tocLinks.forEach(function (a) { a.classList.remove("active"); });
          byId[e.target.id].classList.add("active");
        }
      });
    }, { rootMargin: "-80px 0px -70% 0px" });
    Object.keys(byId).forEach(function (id) { var el = document.getElementById(id); if (el) tio.observe(el); });
  }

  // ------------------------------------------------------------ search
  var overlay = document.getElementById("search"), input = document.getElementById("search-input"),
    results = document.getElementById("search-results"), sel = 0, hits = [];
  function openSearch() {
    if (!overlay) return;
    overlay.hidden = false; input.value = ""; results.innerHTML = '<li class="sr-empty">Type to search every page of the course.</li>';
    setTimeout(function () { input.focus(); }, 0);
    if (!window.SEARCH_INDEX && !document.getElementById("search-index-js")) {
      var s = document.createElement("script"); s.id = "search-index-js"; s.src = ROOT + "assets/search-index.js";
      s.onload = function () { if (input.value) find(); };
      document.head.appendChild(s);
    }
  }
  function closeSearch() { if (overlay) overlay.hidden = true; }
  function find() {
    var q = input.value.trim().toLowerCase();
    var idx = window.SEARCH_INDEX || [];
    if (!q) { results.innerHTML = '<li class="sr-empty">Type to search every page of the course.</li>'; hits = []; return; }
    var terms = q.split(/\s+/);
    hits = [];
    idx.forEach(function (e) {
      var hay = (e.p + " " + e.h + " " + e.x).toLowerCase(), head = (e.p + " " + e.h).toLowerCase(), score = 0;
      for (var i = 0; i < terms.length; i++) {
        if (hay.indexOf(terms[i]) < 0) return;
        score += head.indexOf(terms[i]) >= 0 ? 10 : 1;
      }
      hits.push({ e: e, s: score });
    });
    hits.sort(function (a, b) { return b.s - a.s; });
    hits = hits.slice(0, 40);
    sel = 0;
    if (!hits.length) { results.innerHTML = '<li class="sr-empty">' + (idx.length ? "Nothing found. Try a shorter word." : "Loading the index…") + "</li>"; return; }
    results.innerHTML = hits.map(function (h, i) {
      var x = h.e.x, lx = x.toLowerCase(), at = lx.indexOf(terms[0]);
      var from = Math.max(0, at - 60), snip = (from ? "…" : "") + x.slice(from, from + 200);
      var safe = esc(snip);
      terms.forEach(function (t) {
        if (t.length < 2) return;
        safe = safe.replace(new RegExp("(" + t.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") + ")", "ig"), "<mark>$1</mark>");
      });
      return '<li><a href="' + ROOT + h.e.u + '"' + (i === 0 ? ' class="sel"' : "") + '><span class="sr-page">' + esc(h.e.p) +
        '</span><span class="sr-head">' + esc(h.e.h || h.e.p) + '</span><span class="sr-text">' + safe + "</span></a></li>";
    }).join("");
  }
  function move(d) {
    var as = results.querySelectorAll("a");
    if (!as.length) return;
    as[sel] && as[sel].classList.remove("sel");
    sel = (sel + d + as.length) % as.length;
    as[sel].classList.add("sel"); as[sel].scrollIntoView({ block: "nearest" });
  }
  var sbtn = document.querySelector(".search-btn");
  if (sbtn) sbtn.addEventListener("click", openSearch);
  if (overlay) overlay.addEventListener("click", function (e) { if (e.target === overlay) closeSearch(); });
  if (input) {
    input.addEventListener("input", find);
    input.addEventListener("keydown", function (e) {
      if (e.key === "ArrowDown") { e.preventDefault(); move(1); }
      else if (e.key === "ArrowUp") { e.preventDefault(); move(-1); }
      else if (e.key === "Enter") { var a = results.querySelectorAll("a")[sel]; if (a) { location.href = a.href; closeSearch(); } }
      else if (e.key === "Escape") closeSearch();
    });
  }
  results && results.addEventListener("click", function () { closeSearch(); });
  document.addEventListener("keydown", function (e) {
    var tag = (e.target.tagName || "").toLowerCase();
    if (e.key === "/" && tag !== "input" && tag !== "textarea" && tag !== "select" && !e.ctrlKey && !e.metaKey) { e.preventDefault(); openSearch(); }
    else if (e.key === "Escape") { closeSearch(); setNav(false); }
  });
})();
