/-
  Lecture 2 — Propositions as types, and proving theorems
  =======================================================
  Every code example from the Lecture 2 slides, in slide order.
  Put your cursor inside a `by` block to watch the goal change in the
  infoview — that is the whole point of tactic mode.
-/
import LeanIntro.Lecture1

namespace L2
open L1

/-! ## Slide: a proposition is a type; a proof is a term -/

#check 2 + 2 = 4               -- ⇒ 2 + 2 = 4 : Prop
#check (rfl : 2 + 2 = 4)       -- ⇒ rfl : 2 + 2 = 2 + 2   (accepted as a proof of 2 + 2 = 4)

theorem two_plus_two : 2 + 2 = 4 := rfl

#check two_plus_two            -- ⇒ two_plus_two : 2 + 2 = 4

example : 2 + 2 = 4 := by decide   -- `example` = anonymous theorem

-- `sorry` lets you postpone a proof (Lean prints a warning):
-- theorem later : 1000 * 1000 = 1000000 := sorry

/-! ## Slide: term-mode proofs in propositional logic -/

variable (p q r : Prop)

theorem id_proof : p → p :=
  fun hp => hp

theorem modus_ponens : p → (p → q) → q :=
  fun hp hpq => hpq hp

theorem imp_trans : (p → q) → (q → r) → p → r :=
  fun hpq hqr hp => hqr (hpq hp)

theorem and_swap : p ∧ q → q ∧ p :=
  fun ⟨hp, hq⟩ => ⟨hq, hp⟩

theorem or_swap : p ∨ q → q ∨ p :=
  fun h =>
    match h with
    | Or.inl hp => Or.inr hp
    | Or.inr hq => Or.inl hq

#check @And.intro              -- ⇒ @And.intro : ∀ {a b : Prop}, a → b → a ∧ b

/-! ## Slide: tactic mode — `intro`, `exact`, `apply` -/

theorem imp_trans_tac (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp       -- goal: r          (new hypothesis hp : p)
  apply hqr      -- goal: q          (it suffices to prove q)
  apply hpq      -- goal: p
  exact hp       -- done

/-! ## Slide: `constructor` and `cases` -/

theorem and_swap_tac : p ∧ q → q ∧ p := by
  intro h
  cases h with
  | intro hp hq =>
    constructor
    · exact hq
    · exact hp

theorem or_swap_tac : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp =>
    apply Or.inr
    exact hp
  | inr hq =>
    apply Or.inl
    exact hq

/-! ## Slide: negation and `↔` -/

-- `¬p` is *defined* as `p → False`
theorem not_not_intro' : p → ¬¬p := by
  intro hp hnp
  exact hnp hp

theorem contrapositive (hpq : p → q) : ¬q → ¬p := by
  intro hnq hp
  exact hnq (hpq hp)

theorem and_comm_iff : p ∧ q ↔ q ∧ p := by
  constructor
  · intro ⟨hp, hq⟩
    exact ⟨hq, hp⟩
  · intro ⟨hq, hp⟩
    exact ⟨hp, hq⟩

/-! ## Slide: quantifiers `∀` and `∃` -/

example : ∀ n : Nat, n + 0 = n := by
  intro n
  rfl

example (f : Nat → Nat) (h : ∀ x, f x = x + 1) : f 2 = 3 := by
  simp [h]

example : ∃ n : Nat, n * n = 49 := ⟨7, rfl⟩

example : ∃ n : Nat, n * n = 49 := by
  refine ⟨7, ?_⟩   -- choose the witness, leave the proof as a new goal
  decide

example (n : Nat) (h : n > 0) : ∃ m, n = m + 1 :=
  ⟨n - 1, by omega⟩

/-! ## Slide: equality — `rfl` and `rw` -/

example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c := by
  rw [h₁, h₂]

example (a b : Nat) (h : a = b) : b + 1 = a + 1 := by
  rw [h]

example (a b : Nat) : a + b + 0 = b + a := by
  rw [Nat.add_zero, Nat.add_comm]

/-! ## Slide: `simp` — the simplifier -/

example (xs : List Nat) : (xs ++ []).length = xs.length := by simp

example (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by simp

example (a b : Nat) (h : a = b) : a + 0 = b := by simp [h]

/-! ## Slide: decision procedures — `omega` and `decide` -/

example (x y : Nat) (h : x < y) : x + 1 ≤ y := by omega

example (n : Nat) : 2 * n + 3 > n := by omega

example (a b : Nat) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by omega

example : 17 * 23 = 391 := by decide

example : 10 < 2 ^ 4 := by decide

example : ¬ (3 = 5) := by decide

/-! ## Slide: case analysis on data -/

example (b : Bool) : (b || !b) = true := by
  cases b <;> rfl            -- `<;>` runs `rfl` on every resulting goal

example (n : Nat) : n = 0 ∨ n ≥ 1 := by
  cases n with
  | zero   => exact Or.inl rfl
  | succ k =>
    apply Or.inr
    omega

/-! ## Slide: induction — a first example -/

def doubleRec : Nat → Nat
  | 0     => 0
  | n + 1 => doubleRec n + 2

theorem doubleRec_eq (n : Nat) : doubleRec n = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    -- goal: doubleRec (k + 1) = 2 * (k + 1)
    simp only [doubleRec, ih]
    -- goal: 2 * k + 2 = 2 * (k + 1)
    omega

end L2

/-! ## Slides: worked example — `add_comm` for our own `MyNat`
  Three small lemmas, each by induction on the *second* argument
  (because `add` recurses on its second argument). -/

namespace MyNat

theorem add_zero (n : MyNat) : n + zero = n := rfl

theorem add_succ (n m : MyNat) : n + succ m = succ (n + m) := rfl

theorem zero_add (n : MyNat) : zero + n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add_succ, ih]

theorem succ_add (m n : MyNat) : succ m + n = succ (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add_succ, ih, add_succ]

theorem add_comm (m n : MyNat) : m + n = n + m := by
  induction n with
  | zero =>
    rw [add_zero, zero_add]
  | succ n ih =>
    rw [add_succ, ih, succ_add]

end MyNat

namespace L2
open L1

/-! ## Slide: `add_comm` for the built-in `Nat` -/

theorem my_add_comm (m n : Nat) : m + n = n + m := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- goal: m + (n + 1) = n + 1 + m
    rw [← Nat.add_assoc, ih, Nat.add_right_comm n 1 m]

-- ...or just use the library / a decision procedure:
example (m n : Nat) : m + n = n + m := Nat.add_comm m n
example (m n : Nat) : m + n = n + m := by omega

/-! ## Slides: worked example — properties of list reverse -/

theorem myReverse_append {α : Type} (xs ys : List α) :
    myReverse (xs ++ ys) = myReverse ys ++ myReverse xs := by
  induction xs with
  | nil => simp [myReverse]
  | cons x xs ih => simp [myReverse, ih, List.append_assoc]

theorem myReverse_myReverse {α : Type} (xs : List α) :
    myReverse (myReverse xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [myReverse, myReverse_append, ih]

theorem myLength_append {α : Type} (xs ys : List α) :
    myLength (xs ++ ys) = myLength xs + myLength ys := by
  induction xs with
  | nil => simp [myLength]
  | cons x xs ih =>
    simp only [List.cons_append, myLength, ih]
    omega

-- The standard library already knows these facts:
example (xs : List Nat) : xs.reverse.reverse = xs := by simp
example (xs ys : List Nat) : (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by
  simp [List.reverse_append]

end L2
