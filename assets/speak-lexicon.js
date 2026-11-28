// How the course's notation should sound. The page shows "u ⊨ v"; the voice says "u entails v".
// Plain data plus one function (window.speakable). To add a word, add a line to SYMBOLS or RULES.
(function () {
  "use strict";

  // Single characters (or short sequences) and what to say instead. Spaces are added around them.
  var SYMBOLS = [
    ["⟺", "if and only if"], ["⇔", "if and only if"], ["↔", "if and only if"],
    ["⊨", "entails"], ["⊭", "does not entail"], ["⊢", "proves"], ["⊣", "is left adjoint to"],
    ["∧", "and"], ["∨", "or"], ["¬", "not"], ["⇒", "implies"], ["→", "implies"], ["←", "from"],
    ["∀", "for all"], ["∃", "there exists"], ["∈", "in"], ["∉", "not in"],
    ["⊆", "is a subset of"], ["⊂", "is a proper subset of"], ["∪", "union"], ["∩", "intersection"],
    ["⊓", "meet"], ["⊔", "join"], ["⊗", "Kronecker product"], ["∘", "composed with"],
    ["≤", "is at most"], ["≥", "is at least"], ["≠", "is not equal to"], ["≈", "approximately"],
    ["≡", "is equivalent to"], ["≅", "is isomorphic to"], ["∸", "monus"],
    ["×", "times"], ["·", ","], ["÷", "divided by"], ["±", "plus or minus"], ["√", "square root of"],
    ["∞", "infinity"], ["∑", "sum"], ["Σ", "sum"], ["∏", "product"], ["∫", "integral"],
    ["⊥", "bottom"], ["⊤", "top"], ["∖", "minus"], ["⁄", "over"],
    ["α", "alpha"], ["β", "beta"], ["γ", "gamma"], ["δ", "delta"], ["ε", "epsilon"], ["θ", "theta"],
    ["κ", "kappa"], ["λ", "lambda"], ["μ", "mu"], ["ξ", "xi"], ["π", "pi"], ["ρ", "rho"], ["σ", "sigma"],
    ["τ", "tau"], ["φ", "phi"], ["χ", "chi"], ["ψ", "psi"], ["ω", "omega"], ["Δ", "delta"], ["Γ", "gamma"],
    ["ℕ", "the natural numbers"], ["ℤ", "the integers"], ["ℝ", "the reals"], ["ℂ", "the complex numbers"],
    ["ℚ", "the rationals"], ["−", " minus "], ["⁗", " fourth derivative"], ["|", " "], ["¼", " one quarter"], ["½", " one half"], ["★", "star"], ["✓", "check"], ["…", "..."], ["–", " to "], ["—", ", "],
    ["⌈", "ceiling of "], ["⌉", ""], ["⟨", ""], ["⟩", ""], ["①", "thread one"], ["②", "thread two"],
    ["③", "thread three"], ["④", "thread four"], ["▶", ""], ["›", ""], ["↗", ""], ["⛶", ""],
  ];

  var SUP = { "⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5", "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9", "⁻": "minus ", "⁺": "plus ", "ᵏ": "k", "ⁿ": "n", "ᵖ": "p", "ⁱ": "i" };
  var SUB = { "₀": "0", "₁": "1", "₂": "2", "₃": "3", "₄": "4", "₅": "5", "₆": "6", "₇": "7", "₈": "8", "₉": "9", "ₙ": "n", "ₖ": "k", "ᵢ": "i", "ⱼ": "j" };
  var DIGIT = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"];

  // Patterns, applied in order, before the single symbols.
  var RULES = [
    [/#print axioms/g, "print axioms"],
    [/#(eval|check)\b/g, "$1"],
    [/\b([BUG])([1-3])\b/g, function (_, l, d) { return l + " " + DIGIT[+d]; }],     // B1, U3, G2
    [/\bh\*/g, "h star"],
    [/\bu = 2⁻⁵³/g, "u equals 2 to the minus 53"],
    [/(\d)\s*×\s*10([⁻⁺]?[⁰¹²³⁴⁵⁶⁷⁸⁹]+)/g, function (_, d, e) { return d + " times 10 to the " + sup(e); }],
    [/\b10([⁻⁺]?[⁰¹²³⁴⁵⁶⁷⁸⁹]+)/g, function (_, e) { return "10 to the " + sup(e); }],
    [/\b(\d+(?:\.\d+)?)e([-+]?)(\d+)\b/g, function (_, m, s, e) { return m + " times 10 to the " + (s === "-" ? "minus " : "") + (+e); }],
    [/([A-Za-z)])([⁰¹²³⁴⁵⁶⁷⁸⁹ᵏⁿᵖ]+)/g, function (_, b, e) { var x = sup(e); return b + (x === "2" ? " squared" : x === "3" ? " cubed" : " to the " + x); }],
    [/(\w)·(\w)/g, "$1 times $2"],                                 // n·u (spaced "a · b" is a separator)
    [/:=/g, " is defined as "],
    [/\s\+\s/g, " plus "],
    [/([A-Za-zγρσλ])([₀₁₂₃₄₅₆₇₈₉ₙₖᵢⱼ]+)/g, function (_, b, s) { return b + " " + s.split("").map(function (c) { return SUB[c]; }).join(" "); }],
    [/(\S)\^(\{[^}]*\}|\S+)/g, function (_, b, e) { return b + " to the power " + e.replace(/[{}]/g, ""); }],
    [/\bO\(([^)]+)\)/g, "order $1"],
    [/\bS = \(L \+ H \+ C\)\/3/g, "S equals L plus H plus C, over 3"],
    [/\b(\d+)\/(\d+)\b/g, "$1 out of $2"],                       // 0/20 unsafe
    [/\b([A-Za-z]|\d+)\s*\/\s*([A-Za-z]|\d+)\b/g, "$1 over $2"],  // u/h, 1/6 (single letters only: paths stay)
    [/\s=\s/g, " equals "],
    [/\s<\s/g, " is less than "], [/\s>\s/g, " is greater than "],
    [/`/g, ""],
  ];

  function sup(e) { return e.split("").map(function (c) { return SUP[c] || c; }).join("").replace(/\s+/g, " ").trim(); }

  function esc(s) { return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"); }
  var SYM_RE = new RegExp(SYMBOLS.map(function (p) { return esc(p[0]); }).join("|"), "g");
  var SYM = {};
  SYMBOLS.forEach(function (p) { SYM[p[0]] = p[1]; });

  window.speakable = function (text) {
    var t = String(text);
    RULES.forEach(function (r) { t = t.replace(r[0], r[1]); });
    t = t.replace(SYM_RE, function (c) { var w = SYM[c]; return w ? " " + w + " " : " "; });
    return t.replace(/\s+([,.;:!?])/g, "$1").replace(/\s{2,}/g, " ").trim();
  };
})();
