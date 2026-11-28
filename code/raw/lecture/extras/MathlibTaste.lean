/-
  A taste of Mathlib (shown on the last slides of Lecture 2)
  ==========================================================
  This file is NOT part of the `lean-intro` project, because it needs Mathlib,
  which is a multi-gigabyte download. To try it:

      lake +leanprover-community/mathlib4:lean-toolchain new mathdemo math
      cd mathdemo
      lake exe cache get        # download pre-built Mathlib
      # copy this file into the project, open it in VS Code

  Or paste it into the online editor at https://live.lean-lang.org/
-/
import Mathlib

-- `ring` proves identities in commutative rings
example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

-- `positivity` proves goals of the form `0 < e` / `0 ≤ e`
example (x : ℝ) (hx : 0 < x) : 0 < x ^ 2 + x := by positivity

-- Euclid: there are infinitely many primes (already in the library)
example (n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p := Nat.exists_infinite_primes n

-- `linarith` does linear arithmetic over ordered fields
example (x y : ℝ) (h₁ : x < y) (h₂ : y < 3) : x < 3 := by linarith
