/-
  Exercises — Introduction to Lean 4
  ==================================
  Replace every `sorry` with a definition or a proof.
  The file compiles as-is (with "declaration uses 'sorry'" warnings);
  you are done when those warnings are gone.
  Solutions: `Solutions.lean` (try first!).

  Part A goes with Lecture 1, Parts B–D with Lecture 2.
-/
import LeanIntro.Lecture2

namespace Ex
open L1

/-! ## Part A — functional programming (Lecture 1) -/

-- A1. Define `triple` so that `triple 14 = 42`.
def triple (n : Nat) : Nat := sorry
-- Test (uncomment once defined):  #eval triple 14   -- expect 42

-- A2. Define the product of a list of natural numbers (empty product = 1).
def myProduct : List Nat → Nat := sorry
-- Test:  #eval myProduct [1, 2, 3, 4]   -- expect 24

-- A3. Flatten a tree into a list, in-order (left subtree, root, right subtree).
def treeToList {α : Type} : Tree α → List α := sorry
-- Test:  #eval treeToList t1   -- expect [1, 2, 3]

-- A4. Define a structure `Rect` with fields `width height : Nat`
--     and a function `Rect.area`.  (Write it below — no `sorry` to replace.)

/-! ## Part B — logic (Lecture 2) -/

variable (p q r : Prop)

theorem B1 : p ∧ q → p := sorry

theorem B2 : p ∨ p → p := by
  sorry

theorem B3 : (p → q) → (q → r) → (p → r) := by
  sorry

theorem B4 : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) := by
  sorry

theorem B5 : ¬(p ∨ q) → ¬p := by
  sorry

/-! ## Part C — automation (Lecture 2) -/

theorem C1 (n : Nat) : n * 1 = n := by
  sorry   -- hint: `simp`

theorem C2 (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  sorry   -- hint: `omega`

theorem C3 : 2 ^ 10 = 1024 := by
  sorry   -- hint: `decide`

theorem C4 : ∃ n : Nat, n + n = 10 := by
  sorry   -- hint: provide a witness

end Ex

/-! ## Part D — induction (Lecture 2) -/

namespace Ex
open MyNat

-- D1. Associativity of addition on `MyNat`.  Induct on `c`.
theorem myNat_add_assoc (a b c : MyNat) : a + b + c = a + (b + c) := by
  sorry

open L1

-- D2. `myMap` distributes over `++`.
theorem myMap_append {α β : Type} (f : α → β) (xs ys : List α) :
    myMap f (xs ++ ys) = myMap f xs ++ myMap f ys := by
  sorry

-- D3. Reversing preserves length.  (Hint: `L2.myLength_append`.)
theorem myLength_myReverse {α : Type} (xs : List α) :
    myLength (myReverse xs) = myLength xs := by
  sorry

-- D4 (challenge). Mirroring a tree preserves its size.
theorem size_mirror {α : Type} (t : Tree α) : t.mirror.size = t.size := by
  sorry

end Ex
