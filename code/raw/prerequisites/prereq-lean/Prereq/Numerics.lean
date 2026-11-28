/-
  Prerequisites lecture · Part IV: Just enough numerical computing
  Background for Paper 3 (stencils, iterative solvers, floating-point reductions).

  These are *executable experiments* with `Float` (IEEE-754 binary64), not proofs.
  Their job is to show why the theorems in Paper 3 have the hypotheses they have.
-/
namespace Prereq.Numerics

/-! ## 0. A printing helper

`#eval` shows a `Float` with 6 decimals, which hides tiny errors.
`sci x` prints it in scientific notation instead. -/

def sci (x : Float) : String :=
  if x == 0.0 then "0" else if x.isNaN || x.isInf then toString x else
  let e := (Float.log10 x.abs).floor
  let m := x / Float.pow 10.0 e
  s!"{m}e{e.toInt64}"

#eval sci 0.000123   -- "1.230000e-4"

/-! ## 1. Floating point is not real arithmetic -/

#eval (0.1 + 0.2 : Float) == 0.3          -- false
#eval sci ((0.1 + 0.2) - 0.3)             -- "5.551115e-17"
#eval ((1e16 + 1.0) + 1.0 : Float) == 1e16             -- true: each 1.0 is absorbed
#eval sci ((1e16 + (1.0 + 1.0)) - 1e16)                -- "2.000000e0": same numbers, other order
#eval ((1e308 * 10.0) : Float)                         -- inf: overflow

/-- Unit roundoff for binary64: `u = 2^-53`. -/
def u : Float := Float.pow 2.0 (-53.0)
#eval sci u                -- "1.110223e-16"

/-- `γ n = n u / (1 - n u)`, the constant in classical summation error bounds
    (Higham). Paper 3's tree reduction uses `γ_{⌈log₂ n⌉}` instead of `γ_{n-1}`. -/
def gamma (n : Nat) : Float := n.toFloat * u / (1.0 - n.toFloat * u)
#eval sci (gamma 1000000)  -- "1.110223e-10": recursive (left-to-right) sum of 10^6 terms
#eval sci (gamma 20)       -- "2.220446e-15": tree sum of 10^6 terms, depth ⌈log₂ 10^6⌉ = 20

/-! ## 2. Recursive vs pairwise (tree) summation -/

def sumLeft (xs : List Float) : Float := xs.foldl (· + ·) 0.0

/-- One level of a binary reduction tree: add neighbours pairwise. -/
def pairStep : List Float → List Float
  | a :: b :: rest => (a + b) :: pairStep rest
  | l => l

/-- Pairwise summation. `fuel` bounds the number of tree levels. -/
def sumTreeAux : Nat → List Float → Float
  | _, []          => 0.0
  | _, [x]         => x
  | 0, x :: _      => x                      -- unreachable with enough fuel
  | fuel + 1, xs   => sumTreeAux fuel (pairStep xs)

def sumTree (xs : List Float) : Float := sumTreeAux xs.length xs

def tenths (n : Nat) : List Float := List.replicate n 0.1

-- The exact answer is 100000.
#eval sumLeft (tenths 1000000)     -- 100000.000001: n-1 sequential roundings
#eval sumTree (tenths 1000000)     -- 100000.000000: only ~log₂ n levels of rounding
#eval sci (sumLeft (tenths 1000000) - 100000.0)   -- "1.332883e-6"
#eval sci (sumTree (tenths 1000000) - 100000.0)   -- "0" (here the errors happen to cancel)

/-! ## 3. Finite differences: truncation error vs rounding error

The centered second difference `(f(x+h) - 2f(x) + f(x-h)) / h²` approximates `f''(x)`
with error `O(h²)` (Taylor's theorem). That is the 1-D core of the 5-point stencil.
In floating point the rounding error grows like `u / h²`, so very small `h` is worse. -/

def d2 (f : Float → Float) (x h : Float) : Float :=
  (f (x + h) - 2.0 * f x + f (x - h)) / (h * h)

/-- Error against the exact value `sin'' x = -sin x`. -/
def d2err (h : Float) : Float := (d2 Float.sin 1.0 h - (-(Float.sin 1.0))).abs

#eval [1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6].map (sci ∘ d2err)
-- ["7.009921e-4", "7.012235e-6", "7.008259e-8", "3.025119e-9", "7.579768e-7", "7.806786e-5"]
-- Truncation error falls by ~100× per step (O(h²)) until h ≈ 1e-4,
-- then rounding error (~ u / h²) takes over and the error grows again.

/-! ## 4. Stationary iterative solvers and the spectral radius

Jacobi for `A x = b` iterates `x ← D⁻¹ (b - (A - D) x)`.
It converges for every start iff the spectral radius of the iteration matrix is `< 1`. -/

/-- One Jacobi step for a 2×2 system `[[a, b], [c, d]] x = (e, f)`. -/
def jacobiStep (a b c d e f : Float) (x : Float × Float) : Float × Float :=
  ((e - b * x.2) / a, (f - c * x.1) / d)

def iterate {α : Type} (g : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterate g n (g x)

-- Diagonally dominant: [[4, 1], [2, 5]] x = (1, 2). Iteration matrix has ρ = √(2/20) ≈ 0.32.
#eval iterate (jacobiStep 4 1 2 5 1 2) 50 (0, 0)   -- (0.166667, 0.333333) = (1/6, 1/3)

-- Not dominant: [[1, 3], [2, 1]] x = (4, 3) has solution (1, 1), but ρ = √6 ≈ 2.45 > 1.
#eval iterate (jacobiStep 1 3 2 1 4 3) 20 (0, 0)   -- (-60466175.000000, -60466175.000000): diverges

end Prereq.Numerics
