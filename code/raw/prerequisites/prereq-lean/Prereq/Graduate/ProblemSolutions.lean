/-
  Graduate problem set · Lean part, solutions (problems L1–L6 of `graduate/problems.md`)
-/
import Prereq.Graduate.Algebra
import Prereq.Graduate.Frontier
import Prereq.Specs

namespace Prereq.Graduate.ProblemSolutions
open Prereq.Graduate.Algebra (GaloisConnection)

/-! ### L1 -/
theorem monotone_u {α β : Type} {leA : α → α → Prop} {leB : β → β → Prop}
    {l : α → β} {u : β → α} (gc : GaloisConnection leA leB l u)
    (reflA : ∀ a, leA a a) (transB : ∀ x y z, leB x y → leB y z → leB x z)
    {b b' : β} (h : leB b b') : leA (u b) (u b') :=
  (gc (u b) b').mp (transB _ _ _ (gc.counit reflA b) h)

/-! ### L2 -/
theorem l_u_l {α β : Type} {leA : α → α → Prop} {leB : β → β → Prop}
    {l : α → β} {u : β → α} (gc : GaloisConnection leA leB l u)
    (reflA : ∀ a, leA a a) (reflB : ∀ b, leB b b)
    (transA : ∀ x y z, leA x y → leA y z → leA x z) (a : α) :
    leB (l (u (l a))) (l a) ∧ leB (l a) (l (u (l a))) :=
  ⟨gc.counit reflA (l a), gc.monotone_l reflB transA (gc.unit reflB a)⟩

/-! ### L3: take `u := p`, `v := True`, `s := p ∨ ¬p`, `ctx := True`. -/
theorem em_of_edge_sufficiency
    (T7 : ∀ u v s ctx : Prop, (u → v) → (u ∧ ctx → s) →
      ((v ∧ ctx → s) ↔ ((v ∧ ¬ u) ∧ ctx → s))) :
    ∀ p : Prop, p ∨ ¬ p := by
  intro p
  have h := T7 p True (p ∨ ¬ p) True (fun _ => trivial) (fun ⟨hp, _⟩ => Or.inl hp)
  exact h.mpr (fun ⟨⟨_, hnp⟩, _⟩ => Or.inr hnp) ⟨trivial, trivial⟩

#print axioms em_of_edge_sufficiency   -- does not depend on any axioms

section
open Prereq.Graduate.Frontier
variable {σ ι : Type} (G : EG σ ι) (acc : ι → ι → Prop) (s ctx : σ → Prop)

/-! ### L4 -/
def CompleteUp : Prop :=
  ∀ u v, G.edge u v →
    Entails (fun x => s x ∧ ctx x) (fun x => G.cand v x → G.cand u x) → acc u v

theorem up_complete (hc : CompleteUp G acc s ctx)
    (hroot : ∀ u, u ≠ G.top → G.edge u G.top)
    {u : ι} (hnec : Entails (fun x => s x ∧ ctx x) (G.cand u)) : Up G acc u := by
  cases Classical.em (u = G.top) with
  | inl h => rw [h]; exact Up.root
  | inr h =>
    exact Up.step Up.root (hroot u h) (hc _ _ (hroot u h) (fun x hx _ => hnec x hx))

/-! ### L5 -/
theorem amb_antitone (Fd Fd' Fu : List ι) (sub : ∀ v ∈ Fd, v ∈ Fd') (x : σ) :
    Amb G ctx Fd' Fu x → Amb G ctx Fd Fu x :=
  fun ⟨hu, hn, hc⟩ => ⟨hu, fun ⟨v, hv, hcv⟩ => hn ⟨v, sub v hv, hcv⟩, hc⟩
end

/-! ### L6. Both are proofs of the same proposition `∀ xs, xs.reverse.length = xs.length`.
    Lean's kernel has *definitional proof irrelevance*: any two proofs of a `Prop`
    are definitionally equal. So Paper 2's refactoring can never change the meaning
    of a theorem, only its cost: that is why the statement check is the whole story. -/
example : @Prereq.Specs.rev_len_verbose = @Prereq.Specs.rev_len_term := rfl

end Prereq.Graduate.ProblemSolutions
