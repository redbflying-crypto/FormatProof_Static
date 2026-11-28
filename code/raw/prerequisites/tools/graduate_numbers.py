"""Recompute every derived number quoted in the graduate lectures and problem set.

Run:  python prerequisites/tools/graduate_numbers.py

Standard library only. Each line prints the value and where it is quoted, so a change to a
slide or a problem can be re-checked in one go. Numbers that come from Lean (#eval) or Z3
are *not* recomputed here; they are recorded as comments next to the code that produces them
(`prereq-lean/Prereq/Graduate/*.lean`, `smt/eg_build.py`, `smt/cores.smt2`).
"""
from math import cos, log, pi, sin, sqrt


def wilson(k, n, z=1.96):
    """95% Wilson score interval for k successes in n trials."""
    p = k / n
    d = 1 + z * z / n
    centre = (p + z * z / (2 * n)) / d
    half = z * sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return max(0.0, centre - half), min(1.0, centre + half)


def show(label, value, where):
    print(f"{label:58s} {value:>22s}   [{where}]")


def pct(iv):
    return f"[{iv[0]:.1%}, {iv[1]:.1%}]"


print("== Paper 1 evaluation (Lecture 1, slides 29 and 17 of Lecture 2) ==")
show("EG unsafe 0/20: 95% Wilson interval", pct(wilson(0, 20)), "L1 slide 29")
show("Majority vote unsafe 5/20: 95% Wilson interval", pct(wilson(5, 20)), "L1 slide 29")
show("Oracle precision 22/23 decided acceptances", f"{22 / 23:.1%}", "L1 slide 29, L2 slide 17")
show("Oracle precision: 95% Wilson interval", pct(wilson(22, 23)), "L1 slide 29, L2 slide 17")
show("EG safe >= 149/152: 95% Wilson interval", pct(wilson(149, 152)), "notes only")

print("\n== Paper 2 (Lecture 2, slides 11 and 13; Problem P8) ==")
for g in (1, 2, 3):
    show(f"speculative decoding, gamma={g}, alpha=0.5: tokens/pass", f"{(1 - 0.5 ** (g + 1)) / (1 - 0.5):.3f}", "L2 slide 13")
show("883 tok/s x 48 h: generated tokens", f"{883 * 48 * 3600:.3e}", "L2 slide 13")
show("max acceptances: (100 - 100/3) / 0.02", f"{(100 - 100 / 3) / 0.02:.0f}", "L2 slide 11 (< 5000)")


def score(t, h, k, t_ref=200, h_ref=5000, m=3):
    L, H, C = 100 * (1 - t / t_ref), 100 * (1 - h / h_ref), 100 * k / m
    return (L + H + C) / 3


show("P8 reference proof S", f"{score(200, 5000, 3):.2f}", "P8.1")
show("P8 candidate A S (t=80, h=6000, 3/3)", f"{score(80, 6000, 3):.2f}", "P8.1")
show("P8 candidate B S (t=150, h=1500, 3/3)", f"{score(150, 1500, 3):.2f}", "P8.1")
show("P8 candidate C S (t=20, h=900, 2/3; rejected)", f"{score(20, 900, 2):.2f}", "P8.2")

print("\n== Numerics (Lecture 2, slides 20-23; Problems P10-P12) ==")
u = 2.0 ** -53
f = f4 = abs(sin(1.0))                          # f = sin at x = 1, so |f| = |f''''| = sin 1
show("unit roundoff u = 2^-53", f"{u:.6e}", "L2 slide 19")
show("h* = (48 u |f| / |f''''|)^(1/4)", f"{(48 * u * f / f4) ** 0.25:.6e}", "L2 slide 21 (Lean: 2.701860e-4)")
show("E(h*) = 2 sqrt(u |f| |f''''| / 3)", f"{2 * sqrt(u * f * f4 / 3):.3e}", "L2 slide 21 (~1.0e-8)")
show("truncation constant sin(1)/12", f"{f4 / 12:.6e}", "L2 slide 21 (Lean: 7.012258e-2)")
show("5-point 4th-order formula: h* = (240 u)^(1/6)", f"{(240 * u) ** (1 / 6):.3e}", "P10.2 (~5.5e-3)")

rho = cos(pi / 11)
kappa = (1 + rho) / (1 - rho)
r = (sqrt(kappa) - 1) / (sqrt(kappa) + 1)
show("1-D Laplacian n=10: Jacobi rho = cos(pi/11)", f"{rho:.4f}", "L2 slide 23")
show("Jacobi steps for 1e-10: ln(1e-10)/ln(rho)", f"{log(1e-10) / log(rho):.1f}", "L2 slide 23 (~557)")
show("condition number kappa", f"{kappa:.2f}", "L2 slide 23 (~48.4)")
show("CG Chebyshev factor (sqrt k - 1)/(sqrt k + 1)", f"{r:.4f}", "P12.3")
show("CG Chebyshev steps: 2 r^k <= 1e-10", f"{log(5e-11) / log(r):.1f}", "L2 slide 23, P12.3 (~82)")


def stationary(off, steps, gauss_seidel):
    """Jacobi or Gauss-Seidel on the 3x3 matrix with unit diagonal and `off` elsewhere."""
    A = [[1.0 if i == j else off for j in range(3)] for i in range(3)]
    b = [1 + 2 * off] * 3                       # exact solution (1, 1, 1)
    x = [0.0] * 3
    for _ in range(steps):
        new = x if gauss_seidel else x[:]
        for i in range(3):
            new[i] = (b[i] - sum(A[i][j] * (new if gauss_seidel else x)[j] for j in range(3) if j != i)) / A[i][i]
        x = new
    return max(abs(v - 1) for v in x)


show("Aspd off=0.8: Jacobi error after 50 steps (diverges)", f"{stationary(0.8, 50, False):.3e}", "L2 slide 22")
show("Aspd off=0.8: Gauss-Seidel error after 50 steps", f"{stationary(0.8, 50, True):.3e}", "L2 slide 22")
show("Aspd off=0.4: Jacobi error after 50 steps (rho=0.8)", f"{stationary(0.4, 50, False):.3e}", "P11.3 (~1.4e-5)")
show("0.8^50", f"{0.8 ** 50:.3e}", "P11.3")
