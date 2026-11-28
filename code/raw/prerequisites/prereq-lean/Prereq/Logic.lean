/-
  Prerequisites lecture · Part I: Logic for specifications
  Background for Paper 1 (Acar & Goldweber, *Safe Autoformalization*).

  Everything here is core Lean 4, with no Mathlib.
-/
namespace Prereq.Logic

/-! ## 1. Sufficient and necessary conditions

`c` is *sufficient* for `s` when `c → s`, and *necessary* for `s` when `s → c`. -/

def Sufficient (c s : Prop) : Prop := c → s
def Necessary  (c s : Prop) : Prop := s → c

-- "n is divisible by 4" is sufficient (but not necessary) for "n is even".
example (n : Nat) : Sufficient (n % 4 = 0) (n % 2 = 0) := by
  intro h
  omega

-- "n is even" is necessary (but not sufficient) for "n is divisible by 4".
example (n : Nat) : Necessary (n % 2 = 0) (n % 4 = 0) := by
  intro h
  omega

/-! ## 2. Entailment between predicates (formulas with free variables)

A *formula* over a state space `σ` is modelled as a predicate `σ → Prop`.
`u ⊑ v` ("u entails v", written `u ⊨ v` in the paper) means every state that
satisfies `u` also satisfies `v`. The stronger formula is the one with fewer models. -/

def Entails {σ : Type} (u v : σ → Prop) : Prop := ∀ x, u x → v x

scoped infix:50 " ⊑ " => Entails

theorem Entails.refl {σ : Type} (u : σ → Prop) : u ⊑ u := fun _ h => h

theorem Entails.trans {σ : Type} {u v w : σ → Prop}
    (h₁ : u ⊑ v) (h₂ : v ⊑ w) : u ⊑ w :=
  fun x hu => h₂ x (h₁ x hu)

/-- Strength example: `x > 10` is stronger than `x > 5`. -/
example : (fun x : Nat => x > 10) ⊑ (fun x => x > 5) := by
  intro x h
  omega

/-! ## 3. Satisfiable, valid, and the "entailment as unsatisfiability" trick

A solver decides `u ⊨ v` by checking that `u ∧ ¬v` has **no** model. -/

theorem entails_iff_no_counterexample {σ : Type} (u v : σ → Prop) :
    u ⊑ v ↔ ¬ ∃ x, u x ∧ ¬ v x := by
  constructor
  · intro h ⟨x, hu, hnv⟩
    exact hnv (h x hu)
  · intro h x hu
    -- classical reasoning is needed here: we argue by contradiction
    cases Classical.em (v x) with
    | inl hv => exact hv
    | inr hnv => exact absurd ⟨x, hu, hnv⟩ h

/-! ## 4. Vacuous truth: why "it compiles" is not "it is right"

An inconsistent hypothesis proves anything. Paper 3 calls the agent's habit of
slipping in such hypotheses *specification drift*. -/

theorem vacuous (P : Prop) (h : 2 + 2 = 5) : P := by
  exact absurd h (by decide)

-- Only the hypothesis `n < 0` is unsatisfiable over `Nat`, so this "theorem"
-- says nothing at all about `n`, even though it type-checks.
theorem looks_impressive (n : Nat) (h : n < 0) : n * n = 7 := by
  omega

/-! ## 5. Residual and co-residual of an edge (Paper 1, Section 3)

Given an edge `u ⊨ v` (u stronger):
* the **residual**    `v → u`  strengthens `v` back to `u` by conjunction;
* the **co-residual** `v ∧ ¬u` weakens `u` out to `v` by disjunction.

We prove the decomposition lemmas at the level of propositions. -/

/-- Lemma 3 (Residual decomposition): if `u → v` then `u ↔ v ∧ (v → u)`. -/
theorem residual_decomp {u v : Prop} (h : u → v) : u ↔ (v ∧ (v → u)) :=
  ⟨fun hu => ⟨h hu, fun _ => hu⟩, fun ⟨hv, hvu⟩ => hvu hv⟩

/-- Lemma 5 (Co-residual decomposition): if `u → v` then `v ↔ u ∨ (v ∧ ¬u)`.
    This one needs the law of excluded middle (Boolean, not merely Heyting). -/
theorem coresidual_decomp {u v : Prop} (h : u → v) : v ↔ (u ∨ (v ∧ ¬u)) := by
  constructor
  · intro hv
    cases Classical.em u with
    | inl hu  => exact Or.inl hu
    | inr hnu => exact Or.inr ⟨hv, hnu⟩
  · intro h'
    cases h' with
    | inl hu => exact h hu
    | inr hvnu => exact hvnu.1

/-- The residual is the *right adjoint of conjunction*:
    `r ∧ v → u` holds iff `r → (v → u)` holds. This is plain currying. -/
theorem residual_adjunction {r v u : Prop} : (r ∧ v → u) ↔ (r → (v → u)) :=
  ⟨fun h hr hv => h ⟨hr, hv⟩, fun h ⟨hr, hv⟩ => h hr hv⟩

/-- The co-residual is the *left adjoint of disjunction* (classically):
    `v → u ∨ d` holds iff `v ∧ ¬u → d` holds. -/
theorem coresidual_adjunction {v u d : Prop} : (v → u ∨ d) ↔ (v ∧ ¬u → d) := by
  constructor
  · intro h ⟨hv, hnu⟩
    cases h hv with
    | inl hu => exact absurd hu hnu
    | inr hd => exact hd
  · intro h hv
    cases Classical.em u with
    | inl hu  => exact Or.inl hu
    | inr hnu => exact Or.inr (h ⟨hv, hnu⟩)

/-! ## 6. The two edge-traversal theorems (Paper 1, Theorems 7 and 8)

These are exactly the local checks that drive the downward and upward searches. -/

/-- Theorem 7: if `u` is sufficient for `s` in context, then `v` is sufficient
    iff the co-residual `v ∧ ¬u` is. -/
theorem edge_sufficiency {u v s ctx : Prop} (_huv : u → v) (hu : u ∧ ctx → s) :
    (v ∧ ctx → s) ↔ ((v ∧ ¬u) ∧ ctx → s) := by
  constructor
  · intro h ⟨⟨hv, _⟩, hc⟩
    exact h ⟨hv, hc⟩
  · intro h ⟨hv, hc⟩
    cases Classical.em u with
    | inl hu'  => exact hu ⟨hu', hc⟩
    | inr hnu => exact h ⟨⟨hv, hnu⟩, hc⟩

/-- Theorem 8: if `v` is necessary for `s` in context, then `u` is necessary
    iff the residual `v → u` is. Note that this proof is intuitionistic. -/
theorem edge_necessity {u v s ctx : Prop} (_huv : u → v) (hv : s ∧ ctx → v) :
    (s ∧ ctx → u) ↔ (s ∧ ctx → (v → u)) := by
  constructor
  · intro h hsc _
    exact h hsc
  · intro h hsc
    exact h hsc (hv hsc)

-- Remark: the edge hypothesis `u → v` is not used in either proof. It is what
-- makes `(u, v)` an edge of the graph, so the search only asks these questions
-- along edges, but the equivalences themselves hold for any `u`, `v`.

#print axioms edge_necessity
-- 'Prereq.Logic.edge_necessity' does not depend on any axioms   (intuitionistic)
#print axioms edge_sufficiency
-- 'Prereq.Logic.edge_sufficiency' depends on axioms: [propext, Classical.choice, Quot.sound]

end Prereq.Logic
