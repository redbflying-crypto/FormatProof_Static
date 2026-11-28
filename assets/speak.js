// Speak aloud: read any course page with a local VoiceStudio voice.
//
// The page talks only to its own server (web/serve.py), which forwards /tts/api/... to
// VoiceStudio-web (E:\Tools\VoiceStudio-web) and on to the VoiceStudio engine. No fallback voice:
// if VoiceStudio isn't running, the menu says how to start it.
//
// Pieces: settings (localStorage), block extraction, a playback run with prefetch, the context
// menu (right-click inside the content; Shift + right-click keeps the browser's), the player bar,
// and the settings panel. Needs speak-lexicon.js (window.speakable) first.
(function () {
  "use strict";
  var API = "/tts/api";
  var DEFAULTS = {
    voice: { kind: "template", id: "feat_00_the_librarian", name: "The Librarian", saved: true },
    language: "", quality: "standard", speed: 1, code: false, follow: true,
  };
  var LANGS = [["", "The voice's own language"], ["en", "English"], ["fr", "French"], ["es", "Spanish"],
    ["de", "German"], ["it", "Italian"], ["pt", "Portuguese"], ["ru", "Russian"], ["zh", "Chinese"],
    ["ja", "Japanese"], ["ko", "Korean"], ["hi", "Hindi"], ["auto", "Auto (language-agnostic)"]];
  var QUALITY = [["fast", "Fast", "8 steps: starts in about 3 s; a little rougher."],
    ["standard", "Standard", "16 steps: starts in about 5 s, no pauses. Recommended."],
    ["high", "High", "32 steps: best sound, but slower than real time here, so expect pauses."]];
  var START_HELP = "Start VoiceStudio, then its web app, in PowerShell:<br><code>E:\\Tools\\start-voicestudio.ps1</code><br><code>E:\\Tools\\start-voicestudio-web.ps1</code>";
  var SERVER_HELP = "Speech needs the course server. In the project folder run:<br><code>python web/serve.py</code><br>then open <code>http://127.0.0.1:8767</code>.";

  // ------------------------------------------------------------------ settings
  function loadSettings() {
    var s = {};
    try { s = JSON.parse(localStorage.getItem("fp-speech") || "{}") || {}; } catch (e) { s = {}; }
    var out = {};
    Object.keys(DEFAULTS).forEach(function (k) { out[k] = s[k] !== undefined ? s[k] : DEFAULTS[k]; });
    if (!out.voice || !out.voice.id) out.voice = DEFAULTS.voice;
    return out;
  }
  function saveSettings() { try { localStorage.setItem("fp-speech", JSON.stringify(S)); } catch (e) { } }
  var S = loadSettings();

  function el(tag, attrs, html) {
    var e = document.createElement(tag);
    Object.keys(attrs || {}).forEach(function (k) {
      if (k === "class") e.className = attrs[k];
      else if (k.slice(0, 2) === "on") e.addEventListener(k.slice(2), attrs[k]);
      else e.setAttribute(k, attrs[k]);
    });
    if (html !== undefined) e.innerHTML = html;
    return e;
  }
  function esc(s) { return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;"); }

  // ------------------------------------------------------------------ talking to VoiceStudio (via serve.py)
  var status = { state: "unknown" };
  function checkStatus() {
    if (location.protocol === "file:") { status = { state: "noserver" }; return Promise.resolve(status); }
    return fetch(API + "/status", { cache: "no-store" }).then(function (r) {
      if (r.status === 404 || r.status === 501 || !(r.headers.get("Content-Type") || "").includes("json")) return { state: "noserver" };
      return r.json();
    }).catch(function () { return { state: "noserver" }; }).then(function (s) { status = s; return s; });
  }
  function api(path, opts) {
    return fetch(API + path, opts).then(function (r) {
      if (r.ok) return r;
      return r.json().catch(function () { return {}; }).then(function (b) {
        var err = new Error(b.detail || ("VoiceStudio answered " + r.status));
        err.status = r.status;
        throw err;
      });
    });
  }
  function statusHtml(s) {
    if (s.state === "ready") return '<span class="sp-dot ok"></span>VoiceStudio is ready' + (s.device ? " (" + esc(s.device) + ")" : "");
    if (s.state === "starting") return '<span class="sp-dot warn"></span>VoiceStudio is starting: the first sentence may take ~30 s.';
    if (s.state === "offline") return '<span class="sp-dot off"></span>VoiceStudio isn\'t running.<div class="sp-help">' + START_HELP + "</div>";
    if (s.state === "noserver") return '<span class="sp-dot off"></span>Speech is unavailable here.<div class="sp-help">' + SERVER_HELP + "</div>";
    return '<span class="sp-dot"></span>Checking VoiceStudio…';
  }
  function usable(s) { return s.state === "ready" || s.state === "starting"; }

  // ------------------------------------------------------------------ what to read
  var SKIP = "nav, .crumbs, .prevnext, .tabs, button, textarea, select, input, svg, iframe, object, script, style, " +
    ".deck-frame, .deck-bar, .deck-hint, .anchor, .guess, .notes-toc, .toc, .code-actions, .done-btn, summary, " +
    "[hidden], [aria-hidden='true'], .sp-ignore, .site-footer, .concept-filter, .hero-actions, .gate-done, .map-scroll, .jm-legend, .ribbon";
  var BLOCK = "h1, h2, h3, h4, h5, p, li, tr, dt, dd, blockquote, pre, figcaption, .beat-label, .aha-label, .mini-card, .code-card, .rail-name, .rail-tag, .rail-meta, .thread-meta";
  var HEADISH = /^(H1|H2|H3|H4|H5)$/;

  function readableRoot() {
    var art = document.querySelector("article.content");
    if (!art) return null;
    if (document.body.classList.contains("kind-codefile")) return art.querySelector(".page-head") || art;
    var panel = art.querySelector('[role="tabpanel"]:not([hidden])');
    if (panel) {
      var head = art.querySelector(".page-head");
      return { roots: head ? [head, panel] : [panel] };
    }
    return art;
  }
  function skipped(node) {
    for (var n = node; n && n.nodeType === 1; n = n.parentElement) {
      if (n.matches && n.matches(SKIP)) return true;
      if (n.tagName === "DETAILS" && !n.open) return true;
      if (n.tagName === "PRE" && !S.code) return true;
      if (n.tagName === "ARTICLE") return false;
    }
    return false;
  }
  function ownText(block) {
    if (block.tagName === "TR") {
      return Array.prototype.map.call(block.children, function (c) { return c.textContent.trim(); })
        .filter(Boolean).join(", ");
    }
    var out = [];
    var w = document.createTreeWalker(block, NodeFilter.SHOW_TEXT, null);
    for (var t = w.nextNode(); t; t = w.nextNode()) {
      var p = t.parentElement;
      var inner = p.closest(BLOCK);
      if (inner !== block || skipped(p)) continue;
      out.push(t.nodeValue);
    }
    return out.join("").replace(/\s+/g, " ").trim();
  }
  function collectBlocks(root) {
    var roots = root && root.roots ? root.roots : (root ? [root] : []);
    var raw = [];
    roots.forEach(function (r) {
      r.querySelectorAll(BLOCK).forEach(function (b) {
        if (skipped(b)) return;
        var text = ownText(b);
        if (text && /[\p{L}\p{N}]/u.test(text)) raw.push({ el: b, text: text });
      });
    });
    // groups: a heading joins the block after it; small blocks join until ~200 characters
    var groups = [], cur = null;
    raw.forEach(function (b) {
      var isHead = HEADISH.test(b.el.tagName) || b.el.matches(".beat-label, .aha-label, .rail-name");
      if (cur && (cur.open || (!isHead && cur.text.length < 200 && b.text.length < 200))) {
        cur.els.push(b.el);
        cur.text += sentenceEnd(cur.text) + " " + b.text;
        cur.open = isHead;
      } else {
        cur = { els: [b.el], text: b.text, open: isHead };
        groups.push(cur);
      }
    });
    return groups.map(function (g) { return { els: g.els, text: g.text }; });
  }
  function sentenceEnd(t) { return /[.!?:;…]["'”’)]*$/.test(t) ? "" : "."; }
  function groupOf(groups, node) {
    for (var i = 0; i < groups.length; i++) {
      for (var j = 0; j < groups[i].els.length; j++) {
        if (groups[i].els[j] === node || groups[i].els[j].contains(node) || node.contains && node.contains(groups[i].els[j])) return i;
      }
    }
    return -1;
  }

  // ------------------------------------------------------------------ a playback run
  var audio = new Audio();
  audio.preload = "auto";
  var sample = new Audio();
  var run = null;

  function deferred() {
    var d = {};
    d.promise = new Promise(function (res, rej) { d.resolve = res; d.reject = rej; });
    d.promise.catch(function () { });
    return d;
  }

  function startRun(groups, from, label) {
    stopRun();
    if (!groups.length) { toast("There is nothing to read here."); return; }
    run = { groups: groups.map(function (g) { return { els: g.els, text: g.text, state: "idle", parts: null, planned: deferred() }; }),
      index: from || 0, token: 0, label: label || "", paused: false, wake: null, alive: true,
      controller: new AbortController(), message: "" };
    showPlayer();
    pump(run);
    play(run, run.index);
  }

  function stopRun() {
    if (!run) return;
    run.alive = false;
    run.token++;
    try { run.controller.abort(); } catch (e) { }
    audio.pause();
    audio.removeAttribute("src");
    unhighlight();
    if (run.wake) run.wake();
    run.groups.forEach(function (g) { (g.parts || []).forEach(function (p) { if (p.url) URL.revokeObjectURL(p.url); }); });
    run = null;
    hidePlayer();
  }

  // Prepares groups in order, never more than two ahead of the one playing: one GPU, shared.
  function pump(r) {
    (function next() {
      if (!r.alive) return;
      var g = null, i;
      for (i = r.index; i < Math.min(r.groups.length, r.index + 3); i++) {
        if (r.groups[i].state === "idle") { g = r.groups[i]; break; }
      }
      if (!g) { new Promise(function (res) { r.wake = res; }).then(next); return; }
      prepare(r, g).then(next, next);
    })();
  }

  function prepare(r, g) {
    g.state = "planning";
    var body = { text: window.speakable(g.text), voice: { kind: S.voice.kind, id: S.voice.id },
      language: S.language || null, quality: S.quality };
    if (!body.text) { g.state = "ready"; g.parts = []; g.planned.resolve(); return Promise.resolve(); }
    return api("/speak", { method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify(body), signal: r.controller.signal })
      .then(function (res) { return res.json(); })
      .then(function (plan) {
        if (S.voice.kind === "template" && !S.voice.saved) { S.voice.saved = true; saveSettings(); }
        g.parts = plan.parts.map(function (p) { return { id: p.id, ready: deferred(), url: null }; });
        g.state = "fetching";
        g.planned.resolve();
        var chain = Promise.resolve();
        g.parts.forEach(function (p) {
          chain = chain.then(function () {
            if (!r.alive) throw new Error("stopped");
            return api("/audio/" + p.id + ".mp3", { signal: r.controller.signal })
              .then(function (res) { return res.blob(); })
              .then(function (blob) { p.url = URL.createObjectURL(blob); p.ready.resolve(); });
          });
        });
        return chain.then(function () { g.state = "ready"; });
      })
      .catch(function (err) {
        g.state = "error";
        g.error = err;
        g.planned.reject(err);
        (g.parts || []).forEach(function (p) { p.ready.reject(err); });
      });
  }

  function play(r, i) {
    var token = ++r.token;
    r.index = i;
    if (r.wake) { var w = r.wake; r.wake = null; w(); }
    audio.pause();
    (function group(gi) {
      if (!r.alive || token !== r.token) return;
      if (gi >= r.groups.length) { finish(r); return; }
      r.index = gi;
      if (r.wake) { var w2 = r.wake; r.wake = null; w2(); }
      var g = r.groups[gi];
      highlight(g);
      renderPlayer();
      var waitStart = Date.now();
      var slow = setInterval(function () { if (token === r.token) { setMessage(r, waitMessage(g, Date.now() - waitStart)); } }, 1000);
      setMessage(r, waitMessage(g, 0));
      g.planned.promise.then(function () {
        if (token !== r.token) return;
        (function part(pi) {
          if (!r.alive || token !== r.token) { clearInterval(slow); return; }
          if (pi >= g.parts.length) { clearInterval(slow); group(gi + 1); return; }
          var p = g.parts[pi];
          p.ready.promise.then(function () {
            if (!r.alive || token !== r.token) return;
            clearInterval(slow);
            setMessage(r, "");
            audio.src = p.url;
            audio.playbackRate = S.speed;
            audio.preservesPitch = true;
            audio.onended = function () { if (token === r.token) { audio.removeAttribute("src"); waitStart = Date.now(); slow = setInterval(function () { if (token === r.token) setMessage(r, "Generating…"); }, 1500); part(pi + 1); } };
            if (!r.paused) audio.play().catch(function () { r.paused = true; renderPlayer(); setMessage(r, "Press ▶ to start playback."); });
          }, function (err) { clearInterval(slow); fail(r, err); });
        })(0);
      }, function (err) { clearInterval(slow); fail(r, err); });
    })(i);
  }

  function waitMessage(g, ms) {
    if (S.voice.kind === "template" && !S.voice.saved && g.state === "planning") return "Preparing this voice: its first use saves it in VoiceStudio (~16 s)…";
    if (ms > 9000) return "Loading the voice model (the first sentence after a start takes ~30 s)…";
    return "Generating…";
  }
  function fail(r, err) {
    if (!r.alive || (err && err.name === "AbortError")) return;
    setMessage(r, "Couldn't read this part: " + (err && err.message ? err.message : "unknown error"), true);
    r.paused = true;
    renderPlayer();
  }
  function finish(r) {
    unhighlight();
    setMessage(r, "Finished.");
    r.done = true;
    renderPlayer();
    setTimeout(function () { if (run === r && r.done) stopRun(); }, 2500);
  }

  // ------------------------------------------------------------------ highlight
  var lit = [];
  function unhighlight() { lit.forEach(function (e) { e.classList.remove("speaking"); }); lit = []; }
  function highlight(g) {
    unhighlight();
    if (!S.follow || !g.els.length) return;
    g.els.forEach(function (e) { e.classList.add("speaking"); lit.push(e); });
    var r = g.els[0].getBoundingClientRect();
    if (r.top < 80 || r.bottom > window.innerHeight - 90) g.els[0].scrollIntoView({ block: "center", behavior: "smooth" });
  }

  // ------------------------------------------------------------------ the player bar
  var player = null;
  function buildPlayer() {
    player = el("div", { class: "sp-player", role: "region", "aria-label": "Speech player", hidden: "" });
    player.innerHTML =
      '<div class="sp-info"><span class="sp-voice"></span><span class="sp-pos"></span><span class="sp-msg" aria-live="polite"></span></div>' +
      '<div class="sp-controls">' +
      '<button type="button" class="sp-btn" data-act="prev" aria-label="Previous block">⏮</button>' +
      '<button type="button" class="sp-btn sp-main" data-act="toggle" aria-label="Pause">⏸</button>' +
      '<button type="button" class="sp-btn" data-act="next" aria-label="Next block">⏭</button>' +
      '<button type="button" class="sp-btn" data-act="stop" aria-label="Stop">⏹</button>' +
      '<label class="sp-speed"><span>Speed</span><select data-act="speed" aria-label="Reading speed"></select></label>' +
      '<button type="button" class="sp-btn" data-act="settings" aria-label="Voice settings">⚙</button></div>';
    var sel = player.querySelector("select");
    [0.75, 0.9, 1, 1.1, 1.25, 1.5].forEach(function (v) { sel.appendChild(el("option", { value: v }, v + "×")); });
    player.addEventListener("click", function (e) {
      var b = e.target.closest("[data-act]");
      if (!b || b.tagName === "SELECT") return;
      var act = b.dataset.act;
      if (act === "toggle") toggle();
      else if (act === "stop") stopRun();
      else if (act === "prev" && run) { run.paused = false; play(run, Math.max(0, run.index - 1)); }
      else if (act === "next" && run) { run.paused = false; play(run, Math.min(run.groups.length - 1, run.index + 1)); }
      else if (act === "settings") openPanel(b);
    });
    sel.addEventListener("change", function () { S.speed = +sel.value; audio.playbackRate = S.speed; saveSettings(); syncPanel(); });
    document.body.appendChild(player);
  }
  function showPlayer() { if (!player) buildPlayer(); player.hidden = false; document.body.classList.add("sp-playing"); renderPlayer(); }
  function hidePlayer() { if (player) player.hidden = true; document.body.classList.remove("sp-playing"); }
  function setMessage(r, m, isErr) { r.message = m; r.error = !!isErr; renderPlayer(); }
  function renderPlayer() {
    if (!player || !run) return;
    player.querySelector(".sp-voice").textContent = "🔊 " + (S.voice.name || S.voice.id);
    player.querySelector(".sp-pos").textContent = run.label || ("Block " + Math.min(run.index + 1, run.groups.length) + " of " + run.groups.length);
    var m = player.querySelector(".sp-msg");
    m.textContent = run.message || "";
    m.classList.toggle("err", !!run.error);
    var t = player.querySelector('[data-act="toggle"]');
    var paused = run.paused || audio.paused && !!audio.src && !run.message;
    t.textContent = run.paused ? "▶" : "⏸";
    t.setAttribute("aria-label", run.paused ? "Resume" : "Pause");
    player.querySelector("select").value = String(S.speed);
    player.querySelector('[data-act="prev"]').disabled = run.index <= 0;
    player.querySelector('[data-act="next"]').disabled = run.index >= run.groups.length - 1;
    return paused;
  }
  function toggle() {
    if (!run) return;
    if (run.paused) {
      run.paused = false;
      if (run.error) { run.error = false; var g = run.groups[run.index]; if (g.state === "error") { g.state = "idle"; g.planned = deferred(); } play(run, run.index); }
      else if (audio.getAttribute("src")) audio.play().catch(function () { });
    } else { run.paused = true; audio.pause(); }
    renderPlayer();
  }

  // ------------------------------------------------------------------ the context menu
  var menu = null, menuOpener = null;
  function closeMenu() {
    if (!menu) return;
    menu.remove();
    menu = null;
    if (menuOpener && menuOpener.focus) menuOpener.focus();
  }
  function openMenu(x, y, target, opener) {
    closeMenu();
    menuOpener = opener || null;
    var groups = collectBlocks(readableRoot());
    var at = target ? groupOf(groups, target.closest(BLOCK) || target) : -1;
    var sel = String(window.getSelection ? window.getSelection() : "").trim();
    var code = document.body.classList.contains("kind-codefile");
    menu = el("div", { class: "sp-menu", role: "menu", "aria-label": "Speak aloud" });
    var items = [];
    function item(label, kbd, fn, needsVoice) {
      var b = el("button", { type: "button", role: "menuitem", class: "sp-item" }, '<span>' + label + "</span>" + (kbd ? '<span class="sp-kbd">' + kbd + "</span>" : ""));
      b.dataset.voice = needsVoice ? "1" : "";
      b.addEventListener("click", function () { closeMenu(); fn(); });
      menu.appendChild(b);
      items.push(b);
      return b;
    }
    menu.appendChild(el("div", { class: "sp-menu-head" }, "Speak aloud"));
    item(code ? "Read the page summary" : "Read this page aloud", "", function () { startRun(groups, 0); }, true);
    if (at >= 0) {
      item("Read from here", "", function () { startRun(groups, at); }, true);
      item("Read this paragraph", "", function () { startRun([groups[at]], 0, "This paragraph"); }, true);
    }
    if (sel) item("Read the selection", "", function () { startRun(selectionGroups(sel), 0, "Selection"); }, true);
    if (run) {
      menu.appendChild(el("div", { class: "sp-sep", role: "separator" }));
      item(run.paused ? "Resume" : "Pause", "", toggle, false);
      item("Stop", "", stopRun, false);
    }
    menu.appendChild(el("div", { class: "sp-sep", role: "separator" }));
    item("Voice settings…", "", function () { openPanel(opener); }, false);
    var st = el("div", { class: "sp-menu-status" }, statusHtml(status));
    menu.appendChild(st);
    menu.appendChild(el("div", { class: "sp-menu-foot" }, "Shift + right-click: browser menu"));
    document.body.appendChild(menu);
    // place inside the viewport
    var w = menu.offsetWidth, h = menu.offsetHeight;
    menu.style.left = Math.max(8, Math.min(x, window.innerWidth - w - 8)) + "px";
    menu.style.top = Math.max(8, Math.min(y, window.innerHeight - h - 8)) + "px";
    function applyStatus(s) {
      if (!menu) return;
      st.innerHTML = statusHtml(s);
      items.forEach(function (b) { if (b.dataset.voice) b.disabled = !usable(s); });
    }
    applyStatus(status);
    checkStatus().then(applyStatus);
    var first = items.filter(function (b) { return !b.disabled; })[0] || items[0];
    if (first) first.focus();
    menu.addEventListener("keydown", function (e) {
      var live = items.filter(function (b) { return !b.disabled; });
      var k = live.indexOf(document.activeElement);
      if (e.key === "ArrowDown") { e.preventDefault(); (live[k + 1] || live[0]).focus(); }
      else if (e.key === "ArrowUp") { e.preventDefault(); (live[k - 1] || live[live.length - 1]).focus(); }
      else if (e.key === "Escape" || e.key === "Tab") { e.preventDefault(); closeMenu(); }
    });
  }
  function selectionGroups(text) {
    return text.split(/\n\s*\n/).map(function (t) { return t.replace(/\s+/g, " ").trim(); })
      .filter(Boolean).map(function (t) { return { els: [], text: t }; });
  }

  document.addEventListener("contextmenu", function (e) {
    if (e.shiftKey) return;                                   // the browser's own menu
    var art = e.target.closest && e.target.closest("article.content");
    if (!art || e.target.closest("input, textarea, select, iframe, .sp-menu")) return;
    e.preventDefault();
    var x = e.clientX, y = e.clientY;
    if (!x && !y) { var r = e.target.getBoundingClientRect(); x = r.left + 20; y = r.top + 20; }  // keyboard Menu key
    openMenu(x, y, e.target, e.target);
  });
  // long-press for touch screens that don't send contextmenu
  var press = null;
  document.addEventListener("touchstart", function (e) {
    var art = e.target.closest && e.target.closest("article.content");
    if (!art || e.touches.length !== 1 || e.target.closest("a, button, input, textarea, select, summary")) return;
    var t = e.touches[0], target = e.target;
    press = setTimeout(function () { press = null; openMenu(t.clientX, t.clientY, target, null); }, 650);
  }, { passive: true });
  ["touchend", "touchmove", "touchcancel"].forEach(function (ev) {
    document.addEventListener(ev, function () { if (press) { clearTimeout(press); press = null; } }, { passive: true });
  });
  document.addEventListener("mousedown", function (e) {
    if (menu && !menu.contains(e.target)) closeMenu();
    if (panel && !panel.hidden && !panel.contains(e.target) && !e.target.closest(".speech-settings-btn, .sp-player, .sp-menu")) closePanel();
  });
  window.addEventListener("scroll", function () { if (menu) closeMenu(); }, { passive: true });
  document.addEventListener("keydown", function (e) {
    if (e.key === "Escape") { closeMenu(); closePanel(); }
  });

  // ------------------------------------------------------------------ the settings panel
  var panel = null, panelOpener = null, facets = null, tState = { offset: 0, items: [], total: 0 };
  function buildPanel() {
    panel = el("aside", { class: "sp-panel", role: "dialog", "aria-modal": "true", "aria-labelledby": "sp-title", hidden: "" });
    panel.innerHTML =
      '<div class="sp-panel-head"><h2 id="sp-title">Voice settings</h2><button type="button" class="icon-btn" data-close aria-label="Close voice settings">✕</button></div>' +
      '<div class="sp-panel-body">' +
      '<section class="sp-sec"><div class="sp-status"></div></section>' +
      '<section class="sp-sec"><h3>Voice</h3><p class="sp-current"></p>' +
      '<div class="sp-tabs" role="tablist"><button type="button" role="tab" aria-selected="true" data-tab="tpl">Templates</button><button type="button" role="tab" aria-selected="false" data-tab="mine">My voices</button></div>' +
      '<div class="sp-tab" data-pane="tpl">' +
      '<div class="sp-filters">' +
      '<input type="search" class="sp-q" placeholder="Search voices (e.g. calm, british)…" aria-label="Search voice templates">' +
      '<select data-f="language" aria-label="Language"></select><select data-f="gender" aria-label="Gender"></select>' +
      '<select data-f="age" aria-label="Age"></select><select data-f="pitch" aria-label="Pitch"></select>' +
      '<select data-f="accent" aria-label="Accent"></select><select data-f="use_case" aria-label="Use case"></select>' +
      '<label class="sp-check"><input type="checkbox" data-f="featured" checked> Featured only</label></div>' +
      '<p class="sp-count"></p><ul class="sp-list" data-list="tpl"></ul><button type="button" class="btn small sp-more" hidden>More voices</button></div>' +
      '<div class="sp-tab" data-pane="mine" hidden><p class="sp-note">Voices saved in VoiceStudio itself, such as your clones. Make new ones in the VoiceStudio app.</p><ul class="sp-list" data-list="mine"></ul></div>' +
      "</section>" +
      '<section class="sp-sec"><h3>Reading language</h3><select class="sp-lang" aria-label="Reading language"></select></section>' +
      '<section class="sp-sec"><h3>Quality</h3><div class="sp-quality"></div></section>' +
      '<section class="sp-sec"><h3>Speed <span class="sp-speed-val"></span></h3><input type="range" class="sp-range" min="0.75" max="1.5" step="0.05" aria-label="Reading speed"></section>' +
      '<section class="sp-sec"><h3>What to read</h3>' +
      '<label class="sp-check"><input type="checkbox" data-opt="code"> Read code blocks</label>' +
      '<label class="sp-check"><input type="checkbox" data-opt="follow"> Highlight and follow the text being read</label>' +
      '<p class="sp-note">Hidden answers and solutions are never read until you reveal them.</p></section>' +
      '<section class="sp-sec"><button type="button" class="btn primary sp-test">Test this voice</button></section>' +
      "</div>";
    document.body.appendChild(panel);
    panel.querySelector("[data-close]").addEventListener("click", closePanel);
    panel.querySelectorAll(".sp-tabs [role=tab]").forEach(function (t) {
      t.addEventListener("click", function () {
        panel.querySelectorAll(".sp-tabs [role=tab]").forEach(function (x) { x.setAttribute("aria-selected", String(x === t)); });
        panel.querySelectorAll(".sp-tab").forEach(function (p) { p.hidden = p.dataset.pane !== t.dataset.tab; });
        if (t.dataset.tab === "mine") loadMine();
      });
    });
    var lang = panel.querySelector(".sp-lang");
    LANGS.forEach(function (l) { lang.appendChild(el("option", { value: l[0] }, esc(l[1]))); });
    lang.addEventListener("change", function () { S.language = lang.value; saveSettings(); });
    var q = panel.querySelector(".sp-quality");
    QUALITY.forEach(function (o) {
      var l = el("label", { class: "sp-radio" }, '<input type="radio" name="sp-quality" value="' + o[0] + '"><span><strong>' + o[1] + "</strong> " + esc(o[2]) + "</span>");
      l.querySelector("input").addEventListener("change", function () { S.quality = o[0]; saveSettings(); });
      q.appendChild(l);
    });
    var range = panel.querySelector(".sp-range");
    range.addEventListener("input", function () { S.speed = +(+range.value).toFixed(2); audio.playbackRate = S.speed; saveSettings(); syncPanel(); renderPlayer(); });
    panel.querySelectorAll("[data-opt]").forEach(function (c) {
      c.addEventListener("change", function () { S[c.dataset.opt] = c.checked; saveSettings(); if (c.dataset.opt === "follow" && !c.checked) unhighlight(); });
    });
    var timer = null;
    panel.querySelector(".sp-q").addEventListener("input", function () { clearTimeout(timer); timer = setTimeout(function () { loadTemplates(false); }, 250); });
    panel.querySelectorAll(".sp-filters select, .sp-filters input[type=checkbox]").forEach(function (f) {
      f.addEventListener("change", function () { loadTemplates(false); });
    });
    panel.querySelector(".sp-more").addEventListener("click", function () { loadTemplates(true); });
    panel.querySelector(".sp-test").addEventListener("click", function () {
      startRun([{ els: [], text: "Hello! This is how the course will sound with this voice. Let's read something together." }], 0, "Voice test");
    });
    panel.addEventListener("keydown", function (e) {              // keep focus inside the dialog
      if (e.key !== "Tab") return;
      var f = Array.prototype.filter.call(panel.querySelectorAll("button, input, select, a[href]"), function (x) { return !x.disabled && x.offsetParent !== null; });
      if (!f.length) return;
      if (e.shiftKey && document.activeElement === f[0]) { e.preventDefault(); f[f.length - 1].focus(); }
      else if (!e.shiftKey && document.activeElement === f[f.length - 1]) { e.preventDefault(); f[0].focus(); }
    });
    panel.addEventListener("click", function (e) {
      var s = e.target.closest("[data-sample]");
      if (s) { playSample(s); return; }
      var c = e.target.closest("[data-choose]");
      if (c) {
        S.voice = JSON.parse(c.dataset.choose);
        saveSettings();
        syncPanel();
        renderLists();
        if (run) { var at = run.index, groups = run.groups; stopRun(); startRun(groups, at); }
      }
    });
  }
  function playSample(btn) {
    if (btn.classList.contains("on")) { sample.pause(); btn.classList.remove("on"); btn.textContent = "▶"; return; }
    panel.querySelectorAll("[data-sample].on").forEach(function (b) { b.classList.remove("on"); b.textContent = "▶"; });
    sample.src = btn.dataset.sample;
    btn.classList.add("on");
    btn.textContent = "⏸";
    sample.play().catch(function () { btn.classList.remove("on"); btn.textContent = "▶"; });
    sample.onended = function () { btn.classList.remove("on"); btn.textContent = "▶"; };
  }
  function syncPanel() {
    if (!panel) return;
    panel.querySelector(".sp-current").innerHTML = "Reading with <strong>" + esc(S.voice.name || S.voice.id) + "</strong>" +
      (S.voice.kind === "saved" ? " (your voice)" : " (template)") +
      (S.voice.kind === "template" && !S.voice.saved ? '<br><span class="sp-note">First use saves this template in VoiceStudio (~16 s).</span>' : "");
    panel.querySelector(".sp-lang").value = S.language;
    panel.querySelectorAll("input[name=sp-quality]").forEach(function (r) { r.checked = r.value === S.quality; });
    panel.querySelector(".sp-range").value = S.speed;
    panel.querySelector(".sp-speed-val").textContent = S.speed.toFixed(2).replace(/0$/, "") + "×";
    panel.querySelectorAll("[data-opt]").forEach(function (c) { c.checked = !!S[c.dataset.opt]; });
  }
  function openPanel(opener) {
    if (!panel) buildPanel();
    panelOpener = opener || document.activeElement;
    panel.hidden = false;
    document.body.classList.add("sp-panel-open");
    syncPanel();
    var st = panel.querySelector(".sp-status");
    st.innerHTML = statusHtml(status);
    checkStatus().then(function (s) {
      st.innerHTML = statusHtml(s);
      if (usable(s)) { if (!facets) loadFacets(); else if (!tState.items.length) loadTemplates(false); }
    });
    setTimeout(function () { panel.querySelector("[data-close]").focus(); }, 0);
  }
  function closePanel() {
    if (!panel || panel.hidden) return;
    panel.hidden = true;
    sample.pause();
    document.body.classList.remove("sp-panel-open");
    if (panelOpener && panelOpener.focus) panelOpener.focus();
  }
  function fillSelect(sel, label, values) {
    sel.innerHTML = "";
    sel.appendChild(el("option", { value: "" }, "Any " + label));
    values.forEach(function (v) { sel.appendChild(el("option", { value: v.value }, esc(v.label || v.value) + (v.count ? " (" + v.count + ")" : ""))); });
  }
  function loadFacets() {
    api("/templates/facets").then(function (r) { return r.json(); }).then(function (f) {
      facets = f;
      var F = function (n) { return panel.querySelector('[data-f="' + n + '"]'); };
      fillSelect(F("language"), "language", f.languages || []);
      fillSelect(F("gender"), "gender", f.genders || []);
      fillSelect(F("age"), "age", f.ages || []);
      fillSelect(F("pitch"), "pitch", f.pitches || []);
      fillSelect(F("accent"), "accent", f.accents || []);
      fillSelect(F("use_case"), "use case", (f.categories || []).map(function (c) { return { value: c.id, label: c.name, count: c.count }; }));
      F("language").value = "English";
      loadTemplates(false);
    }).catch(function (e) { panel.querySelector(".sp-count").textContent = e.message; });
  }
  function loadTemplates(more) {
    if (!facets) return;
    var p = new URLSearchParams();
    var q = panel.querySelector(".sp-q").value.trim();
    if (q) p.set("q", q);
    ["language", "gender", "age", "pitch", "accent", "use_case"].forEach(function (n) {
      var v = panel.querySelector('[data-f="' + n + '"]').value;
      if (v) p.set(n, v);
    });
    if (panel.querySelector('[data-f="featured"]').checked) p.set("featured", "true");
    p.set("limit", "30");
    p.set("offset", String(more ? tState.offset + 30 : 0));
    api("/templates?" + p.toString()).then(function (r) { return r.json(); }).then(function (res) {
      tState.offset = res.offset;
      tState.total = res.total;
      tState.items = more ? tState.items.concat(res.items) : res.items;
      renderLists();
    }).catch(function (e) { panel.querySelector(".sp-count").textContent = e.message; });
  }
  var mine = null;
  function loadMine() {
    if (mine) { renderLists(); return; }
    api("/voices").then(function (r) { return r.json(); }).then(function (res) { mine = res.voices || []; renderLists(); })
      .catch(function (e) { panel.querySelector('[data-list="mine"]').innerHTML = '<li class="sp-note">' + esc(e.message) + "</li>"; });
  }
  function voiceRow(v, kind) {
    var chosen = S.voice.kind === kind && S.voice.id === v.id;
    var choice = { kind: kind, id: v.id, name: v.name, saved: kind === "saved" || !!v.saved };
    var sampleUrl = kind === "template" ? API + "/templates/" + encodeURIComponent(v.id) + "/preview"
      : (v.has_sample ? API + "/voices/" + encodeURIComponent(v.id) + "/sample" : "");
    var tags = (v.tags || []).concat(v.language ? [v.language] : []).map(function (t) { return '<span class="sp-tag">' + esc(t) + "</span>"; }).join("");
    return '<li class="sp-voice-row' + (chosen ? " chosen" : "") + '">' +
      (sampleUrl ? '<button type="button" class="sp-play" data-sample="' + esc(sampleUrl) + '" aria-label="Play a sample of ' + esc(v.name) + '">▶</button>' : '<span class="sp-play off" aria-hidden="true">·</span>') +
      '<button type="button" class="sp-choose" data-choose="' + esc(JSON.stringify(choice)) + '" aria-pressed="' + chosen + '"><span class="sp-name">' + esc(v.name) +
      (kind === "template" && v.saved ? ' <span class="sp-badge">saved</span>' : "") + (chosen ? ' <span class="sp-badge on">in use</span>' : "") +
      '</span><span class="sp-tags">' + tags + "</span></button></li>";
  }
  function renderLists() {
    if (!panel) return;
    var tl = panel.querySelector('[data-list="tpl"]');
    tl.innerHTML = tState.items.map(function (v) { return voiceRow(v, "template"); }).join("") || '<li class="sp-note">No voice matches these filters.</li>';
    panel.querySelector(".sp-count").textContent = tState.total ? tState.total + " voice" + (tState.total === 1 ? "" : "s") + (facets ? " of " + facets.total : "") : "";
    panel.querySelector(".sp-more").hidden = tState.items.length >= tState.total;
    if (mine) panel.querySelector('[data-list="mine"]').innerHTML = mine.map(function (v) { return voiceRow(v, "saved"); }).join("") || '<li class="sp-note">No saved voices in VoiceStudio yet.</li>';
  }

  // ------------------------------------------------------------------ small helpers and wiring
  function toast(msg) {
    var t = el("div", { class: "sp-toast", role: "status" }, esc(msg));
    document.body.appendChild(t);
    setTimeout(function () { t.remove(); }, 2600);
  }
  var speakBtn = document.querySelector(".speak-btn");
  if (speakBtn) speakBtn.addEventListener("click", function (e) {
    e.stopPropagation();
    var r = speakBtn.getBoundingClientRect();
    if (menu) { closeMenu(); return; }
    openMenu(r.right - 250, r.bottom + 6, null, speakBtn);
  });
  speakBtn && speakBtn.addEventListener("mousedown", function (e) { e.stopPropagation(); });
  var gear = document.querySelector(".speech-settings-btn");
  if (gear) gear.addEventListener("click", function () { if (panel && !panel.hidden) closePanel(); else openPanel(gear); });
  audio.addEventListener("pause", renderPlayer);
  audio.addEventListener("play", renderPlayer);
  // switching lecture tabs while reading: stop, because the blocks being read are no longer shown
  document.querySelectorAll('.tabs [role="tab"]').forEach(function (t) {
    t.addEventListener("click", function () { if (run && run.groups.some(function (g) { return g.els.length; })) stopRun(); });
  });
  window.addEventListener("pagehide", stopRun);
  window.FP_SPEECH = { collectBlocks: function () { return collectBlocks(readableRoot()); }, settings: S, status: function () { return status; } };
})();
