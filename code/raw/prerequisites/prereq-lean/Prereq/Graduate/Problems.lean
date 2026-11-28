/-
  Graduate problem set · Lean part (problems L1–L6 of `graduate/problems.md`)
  Replace each `sorry`. Solutions: `ProblemSolutions.lean`.
-/
import Prereq.Graduate.Algebra
import Prereq.Graduate.Frontier
import Prereq.Specs

namespace Prereq.Graduate.Problems
open Prereq.Graduate.Algebra (GaloisConnection)

/-! ### L1. The right adjoint is monotone. -/
theorem monotone_u {α β : Type} {leA : α → α → Prop} {leB : β → β → Prop}
    {l : α → β} {u : β → α} (gc : GaloisConnection leA leB l u)
    (reflA : ∀ a, leA a a) (transB : ∀ x y z, leB x y → leB y z → leB x z)
    {b b' : β} (h : leB b b') : leA (u b) (u b') := by
  sorry

/-! ### L2. `l ∘ u ∘ l = l` up to the preorder (both inequalities). -/
theorem l_u_l {α β : Type} {leA : α → α → Prop} {leB : β → β → Prop}
    {l : α → β} {u : β → α} (gc : GaloisConnection leA leB l u)
    (reflA : ∀ a, leA a a) (reflB : ∀ b, leB b b)
    (transA : ∀ x y z, leA x y → leA y z → leA x z) (a : α) :
    leB (l (u (l a))) (l a) ∧ leB (l a) (l (u (l a))) := by
  sorry

/-! ### L3. Paper 1's Theorem 7 (edge sufficiency) implies excluded middle.
    Prove it without `Classical`; check with `#print axioms`. -/
theorem em_of_edge_sufficiency
    (T7 : ∀ u v s ctx : Prop, (u → v) → (u ∧ ctx → s) →
      ((v ∧ ctx → s) ↔ ((v ∧ ¬ u) ∧ ctx → s))) :
    ∀ p : Prop, p ∨ ¬ p := by
  sorry

section
open Prereq.Graduate.Frontier
variable {σ ι : Type} (G : EG σ ι) (acc : ι → ι → Prop) (s ctx : σ → Prop)

/-! ### L4. Completeness of the upward search (dual of `down_complete`). -/
def CompleteUp : Prop :=
  ∀ u v, G.edge u v →
    Entails (fun x => s x ∧ ctx x) (fun x => G.cand v x → G.cand u x) → acc u v

theorem up_complete (hc : CompleteUp G acc s ctx)
    (hroot : ∀ u, u ≠ G.top → G.edge u G.top)
    {u : ι} (hnec : Entails (fun x => s x ∧ ctx x) (G.cand u)) : Up G acc u := by
  sorry

/-! ### L5. Monotonicity of the residue: a larger sufficient frontier
    can only shrink the ambiguity residue. -/
theorem amb_antitone (Fd Fd' Fu : List ι) (sub : ∀ v ∈ Fd, v ∈ Fd') (x : σ) :
    Amb G ctx Fd' Fu x → Amb G ctx Fd Fu x := by
  sorry
end

/-! ### L6. Why is this `rfl`? (Answer in a comment, then close the goal.) -/
example : @Prereq.Specs.rev_len_verbose = @Prereq.Specs.rev_len_term := by
  sorry

end Prereq.Graduate.Problems
