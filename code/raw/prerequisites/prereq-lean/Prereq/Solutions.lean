/-
  Prerequisites lecture · Solutions to the Lean exercises
-/
import Prereq.Logic
import Prereq.Specs

namespace Prereq.Solutions
open Prereq.Logic

/-- B1. Sufficient (6 ∣ n ⇒ 3 ∣ n). It is not necessary: n = 3. -/
example (n : Nat) : Sufficient (n % 6 = 0) (n % 3 = 0) := by
  intro h
  omega

/-- B2. -/
example {σ : Type} (p q : σ → Prop) : (fun x => p x ∧ q x) ⊑ p :=
  fun _ h => h.1

/-- B3. Stronger conditions (higher in the graph) stay sufficient. -/
theorem suff_of_stronger {c c' s : Prop} (h : c' → c) (hc : Sufficient c s) :
    Sufficient c' s :=
  fun hc' => hc (h hc')

/-- B4. Weaker conditions (lower in the graph) stay necessary. -/
theorem nec_of_weaker {c c' s : Prop} (h : c → c') (hc : Necessary c s) :
    Necessary c' s :=
  fun hs => h (hc hs)

/-- B5. -/
theorem suff_or {c₁ c₂ s : Prop} (h₁ : Sufficient c₁ s) (h₂ : Sufficient c₂ s) :
    Sufficient (c₁ ∨ c₂) s :=
  fun h => h.elim h₁ h₂

/-- B6. -/
theorem nec_and {c₁ c₂ s : Prop} (h₁ : Necessary c₁ s) (h₂ : Necessary c₂ s) :
    Necessary (c₁ ∧ c₂) s :=
  fun hs => ⟨h₁ hs, h₂ hs⟩

/-- B7. `2 · sumTo n = n² + n ≤ 2n²` because `n ≤ n²`. -/
theorem sumTo_le_sq (n : Nat) : Specs.sumTo n ≤ n * n := by
  have h₁ := Specs.sumTo_closed n
  have h₂ := Nat.le_mul_self n
  rw [Nat.mul_succ] at h₁
  omega

/-- B8. One short answer; `simp [Nat.add_comm]` also works. -/
theorem append_len (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  rw [List.length_append, Nat.add_comm]

end Prereq.Solutions
