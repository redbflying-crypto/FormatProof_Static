/-
  Prerequisites lecture · Lean exercises (Part B of `exercises.md`)
  Replace every `sorry`. Solutions are in `Solutions.lean`.
-/
import Prereq.Logic
import Prereq.Specs

namespace Prereq.Exercises
open Prereq.Logic

/-- B1. Is `n % 6 = 0` sufficient or necessary for `n % 3 = 0`? Prove the true one. -/
example (n : Nat) : Sufficient (n % 6 = 0) (n % 3 = 0) := by
  sorry

/-- B2. A conjunction is stronger than each conjunct. -/
example {σ : Type} (p q : σ → Prop) : (fun x => p x ∧ q x) ⊑ p := by
  sorry

/-- B3. Strengthening a sufficient condition keeps it sufficient
    ("safe to enforce" is preserved by going *down* the Entailment Graph... or up?). -/
theorem suff_of_stronger {c c' s : Prop} (h : c' → c) (hc : Sufficient c s) :
    Sufficient c' s := by
  sorry

/-- B4. The dual: weakening a necessary condition keeps it necessary. -/
theorem nec_of_weaker {c c' s : Prop} (h : c → c') (hc : Necessary c s) :
    Necessary c' s := by
  sorry

/-- B5. Disjunction of sufficient conditions is sufficient (why Paper 1 returns ⋁ F↓). -/
theorem suff_or {c₁ c₂ s : Prop} (h₁ : Sufficient c₁ s) (h₂ : Sufficient c₂ s) :
    Sufficient (c₁ ∨ c₂) s := by
  sorry

/-- B6. Conjunction of necessary conditions is necessary (why Paper 1 returns ⋀ F↑). -/
theorem nec_and {c₁ c₂ s : Prop} (h₁ : Necessary c₁ s) (h₂ : Necessary c₂ s) :
    Necessary (c₁ ∧ c₂) s := by
  sorry

/-- B7. Finish the "faithful sorry" from `Specs.lean`. Hint: use `Specs.sumTo_closed`
    and `Nat.le_mul_self`. -/
theorem sumTo_le_sq (n : Nat) : Specs.sumTo n ≤ n * n := by
  sorry

/-- B8. Refactor: give a proof with as few tokens as you can. -/
theorem append_len (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append]
    rw [List.length_cons, List.length_cons]
    rw [ih]
    rw [Nat.add_assoc]

end Prereq.Exercises
