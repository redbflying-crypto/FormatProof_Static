/-
  Solutions to `Exercises.lean`
  =============================
  Most exercises have many correct answers; these are just one each.
-/
import LeanIntro.Lecture2

namespace Sol
open L1

/-! ## Part A -/

def triple (n : Nat) : Nat := 3 * n
#eval triple 14                      -- ⇒ 42

def myProduct : List Nat → Nat
  | []      => 1
  | x :: xs => x * myProduct xs
#eval myProduct [1, 2, 3, 4]         -- ⇒ 24

def treeToList {α : Type} : Tree α → List α
  | .leaf       => []
  | .node l x r => treeToList l ++ [x] ++ treeToList r
#eval treeToList t1                  -- ⇒ [1, 2, 3]

structure Rect where
  width  : Nat
  height : Nat
  deriving Repr

def Rect.area (r : Rect) : Nat := r.width * r.height
#eval (Rect.mk 3 4).area             -- ⇒ 12

/-! ## Part B -/

variable (p q r : Prop)

theorem B1 : p ∧ q → p :=
  fun h => h.1

theorem B2 : p ∨ p → p := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hp => exact hp

theorem B3 : (p → q) → (q → r) → (p → r) := by
  intro hpq hqr hp
  exact hqr (hpq hp)

theorem B4 : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) := by
  constructor
  · intro ⟨⟨hp, hq⟩, hr⟩
    exact ⟨hp, ⟨hq, hr⟩⟩
  · intro ⟨hp, ⟨hq, hr⟩⟩
    exact ⟨⟨hp, hq⟩, hr⟩

theorem B5 : ¬(p ∨ q) → ¬p := by
  intro hnpq hp
  apply hnpq
  exact Or.inl hp

/-! ## Part C -/

theorem C1 (n : Nat) : n * 1 = n := by simp

theorem C2 (a b : Nat) (h : a ≤ b) : a < b + 1 := by omega

theorem C3 : 2 ^ 10 = 1024 := by decide

theorem C4 : ∃ n : Nat, n + n = 10 := ⟨5, rfl⟩

end Sol

/-! ## Part D -/

namespace Sol
open MyNat

theorem myNat_add_assoc (a b c : MyNat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    -- goal: a + b + succ c = a + (b + succ c)
    rw [add_succ, add_succ, add_succ, ih]

open L1

theorem myMap_append {α β : Type} (f : α → β) (xs ys : List α) :
    myMap f (xs ++ ys) = myMap f xs ++ myMap f ys := by
  induction xs with
  | nil => simp [myMap]
  | cons x xs ih => simp [myMap, ih]

theorem myLength_myReverse {α : Type} (xs : List α) :
    myLength (myReverse xs) = myLength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [myReverse, L2.myLength_append, ih, myLength]
    omega

theorem size_mirror {α : Type} (t : Tree α) : t.mirror.size = t.size := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr =>
    simp only [Tree.mirror, Tree.size, ihl, ihr]
    omega

end Sol
