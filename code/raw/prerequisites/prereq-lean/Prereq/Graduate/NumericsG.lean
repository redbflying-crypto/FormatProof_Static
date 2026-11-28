/-
  Graduate lecture 2 · Numerical analysis for formalizers
  Executable `Float` (IEEE-754 binary64) experiments. They illustrate the hypotheses
  of the theorems Paper 3 formalizes: rounding models, stencil error, solver convergence.
-/
import Prereq.Numerics

namespace Prereq.Graduate.NumericsG
open Prereq.Numerics (sci u gamma sumLeft sumTree tenths d2err)

/-! ## 1. The standard model fails outside the normal range (FLX vs FLT)

`fl(x ∘ y) = (x ∘ y)(1 + δ)` with `|δ| ≤ u` holds only if no underflow or overflow
occurs. Flocq calls the unbounded-exponent model FLX and the bounded one FLT. -/

-- Product of two normal numbers lands in the subnormal range:
-- the relative error of `1e-160 * 1e-160` is about 1e-5, not ≤ u ≈ 1.1e-16.
#eval sci (((1e-160 * 1e-160) * 1e300 - 1e-20) / 1e-20)   -- "-1.113282e-5"
-- Underflow to zero: relative error 1.
#eval (1e-200 * 1e-200 : Float) == 0.0                     -- true

/-! ## 2. Bounds versus reality for summation of n = 10⁶ copies of 0.1 -/

def absSum (xs : List Float) : Float := xs.foldl (fun a x => a + x.abs) 0.0

/-- Kahan compensated summation. -/
def kahan (xs : List Float) : Float :=
  (xs.foldl (fun (s, c) x =>
    let y := x - c
    let t := s + y
    (t, (t - s) - y)) (0.0, 0.0)).1

#eval sci ((sumLeft (tenths 1000000) - 100000.0).abs)         -- observed recursive error   "1.332883e-6"
#eval sci (gamma 999999 * absSum (tenths 1000000))             -- worst-case bound γ_{n-1} Σ|xᵢ|   "1.110222e-5"
#eval sci (Float.sqrt 1000000.0 * u * absSum (tenths 1000000)) -- "probabilistic" √n·u·Σ|xᵢ|   "1.110223e-8"
#eval sci ((kahan (tenths 1000000) - 100000.0).abs)           -- compensated   "0"
-- The observed error is ~10% of the worst case but ~100× the √n estimate:
-- the √n heuristic assumes independent, mean-zero rounding errors, and adding the
-- same constant again and again produces correlated errors.

/-! ## 3. Choosing the step of a finite difference

For `D²f(x) = (f(x+h) - 2f(x) + f(x-h))/h²`:
truncation `≈ h² |f⁗|/12`, rounding `≈ 4u|f|/h²`, so `h* = (48u|f|/|f⁗|)^{1/4}`. -/

def hstar : Float := Float.pow (48.0 * u) 0.25     -- |f| = |f⁗| = sin 1 for f = sin at x = 1
#eval sci hstar                                    -- "2.701860e-4"
#eval sci (d2err hstar)                            -- "4.848102e-9"
#eval sci (Float.sin 1.0 / 12.0)                   -- predicted truncation constant   "7.012258e-2"
#eval sci (d2err 0.1 / 0.01)                       -- measured: error / h² at h = 0.1   "7.009921e-2"

/-! ## 4. Jacobi, Gauss–Seidel and the Ostrowski–Reich theorem

Dense matrices as `Array (Array Float)`. -/

abbrev Vec := Array Float
abbrev Mat := Array (Array Float)

def get (x : Vec) (i : Nat) : Float := x.getD i 0.0
def entry (A : Mat) (i j : Nat) : Float := (A.getD i #[]).getD j 0.0

def matVec (A : Mat) (x : Vec) : Vec :=
  A.map fun row => (List.range row.size).foldl (fun s j => s + row.getD j 0.0 * get x j) 0.0

def dot (x y : Vec) : Float := (List.range x.size).foldl (fun s i => s + get x i * get y i) 0.0
def norm (x : Vec) : Float := Float.sqrt (dot x x)
def sub (x y : Vec) : Vec := Array.ofFn (n := x.size) fun i => get x i - get y i
def residual (A : Mat) (b x : Vec) : Float := norm (sub b (matVec A x))

/-- Jacobi: every component uses the *old* iterate. -/
def jacobi (A : Mat) (b x : Vec) : Vec :=
  Array.ofFn (n := x.size) fun i =>
    let s := (List.range x.size).foldl
      (fun s j => if j == i.val then s else s + entry A i j * get x j) 0.0
    (get b i - s) / entry A i i

/-- Gauss–Seidel: components are overwritten in place, so later ones use new values. -/
def gaussSeidel (A : Mat) (b x : Vec) : Vec :=
  (List.range x.size).foldl (fun x i =>
    let s := (List.range x.size).foldl
      (fun s j => if j == i then s else s + entry A i j * get x j) 0.0
    x.set! i ((get b i - s) / entry A i i)) x

def iter (f : Vec → Vec) : Nat → Vec → Vec
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- Symmetric positive definite (eigenvalues 2.6, 0.2, 0.2) but *not* diagonally dominant. -/
def Aspd : Mat := #[#[1.0, 0.8, 0.8], #[0.8, 1.0, 0.8], #[0.8, 0.8, 1.0]]
def bspd : Vec := #[2.6, 2.6, 2.6]                 -- exact solution (1, 1, 1)
def x0 : Vec := #[0.0, 0.0, 0.0]

-- Jacobi's iteration matrix I - A has eigenvalues -1.6, 0.8, 0.8, so ρ = 1.6 > 1: diverges.
#eval sci (residual Aspd bspd (iter (jacobi Aspd bspd) 50 x0))        -- "7.236576e10"
-- Ostrowski–Reich: A SPD ⇒ Gauss–Seidel converges.
#eval sci (residual Aspd bspd (iter (gaussSeidel Aspd bspd) 50 x0))   -- "2.854964e-8"

/-! ## 5. Conjugate gradients on the 1-D Laplacian

`A = tridiag(-1, 2, -1)` of size n has eigenvalues `2 - 2cos(kπ/(n+1))`.
CG terminates in at most n steps in exact arithmetic; with `b = 1` only the
eigenvectors symmetric about the middle are excited, so it needs ⌈n/2⌉ steps. -/

def lap (n : Nat) : Mat :=
  Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j =>
    if i.val == j.val then 2.0
    else if i.val + 1 == j.val || j.val + 1 == i.val then -1.0 else 0.0

def ones (n : Nat) : Vec := Array.replicate n 1.0
def zeros (n : Nat) : Vec := Array.replicate n 0.0
def axpy (a : Float) (x y : Vec) : Vec := Array.ofFn (n := y.size) fun i => a * get x i + get y i

/-- CG from `x = 0`; returns the residual norm after each step. -/
def cgResiduals (A : Mat) (b : Vec) : Nat → List Float :=
  go (zeros b.size) b b
where
  go (x r p : Vec) : Nat → List Float
    | 0 => []
    | k + 1 =>
      let Ap := matVec A p
      let rr := dot r r
      let α := rr / dot p Ap
      let x' := axpy α p x
      let r' := axpy (-α) Ap r
      let β := dot r' r' / rr
      norm r' :: go x' r' (axpy β p r') k

#eval (cgResiduals (lap 10) (ones 10) 5).map sci
-- ["6.324555e0", "4.898979e0", "3.464102e0", "2.000000e0", "0"]: exact after 5 = ⌈10/2⌉ steps
-- Jacobi on the same system: ρ(G) = cos(π/11) ≈ 0.9595, so ~23 / 0.0413 ≈ 557 steps per 10⁻¹⁰.
#eval [50, 200, 600].map fun k => sci (residual (lap 10) (ones 10) (iter (jacobi (lap 10) (ones 10)) k (zeros 10)))
-- ["3.751589e-1", "7.594253e-4", "4.979720e-11"]

end Prereq.Graduate.NumericsG
