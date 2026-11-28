/-
  Graduate lecture 1 · Frontier searches on an Entailment Graph, with soundness proofs
  A core-Lean model of Paper 1, Section 4 (Theorems 23–24 and the ambiguity residue).

  The oracle `acc` is an *arbitrary* relation: think of it as the LLM.
  Everything below is proved from one hypothesis about it: soundness on edges.
-/
namespace Prereq.Graduate.Frontier

variable {σ ι : Type}

def Entails (u v : σ → Prop) : Prop := ∀ x, u x → v x
scoped infix:50 " ⊑ " => Entails

/-- An Entailment Graph over candidate names `ι` and states `σ`. -/
structure EG (σ ι : Type) where
  cand     : ι → σ → Prop
  edge     : ι → ι → Prop                       -- `edge u v`: u strictly entails v
  edge_ent : ∀ u v, edge u v → cand u ⊑ cand v
  bot      : ι
  top      : ι
  bot_spec : ∀ x, ¬ cand bot x                  -- ⊥ = False
  top_spec : ∀ x, cand top x                    -- ⊤ = True

variable (G : EG σ ι) (acc : ι → ι → Prop) (s ctx : σ → Prop)

/-! ## Downward search (sufficient frontier) -/

/-- Nodes the downward search can reach from ⊥, crossing only accepted edges. -/
inductive Down : ι → Prop
  | root : Down G.bot
  | step {u v : ι} : Down u → G.edge u v → acc u v → Down v

/-- The oracle is sound for the downward search if it accepts an edge only when
    the co-residual check `(v ∧ ¬u) ∧ ctx ⊨ s` really holds. -/
def SoundDown : Prop :=
  ∀ u v, G.edge u v → acc u v → (fun x => (G.cand v x ∧ ¬ G.cand u x) ∧ ctx x) ⊑ s

/-- **Safety (Paper 1, Thm 23, sufficient half).** Every node the search reaches is
    sufficient for `s` in context, whatever the candidate pool looks like. -/
theorem down_sound (hs : SoundDown G acc s ctx) {v : ι} (hv : Down G acc v) :
    (fun x => G.cand v x ∧ ctx x) ⊑ s := by
  induction hv with
  | root => intro x ⟨hb, _⟩; exact absurd hb (G.bot_spec x)
  | @step u v _ he ha ih =>
    intro x ⟨hvx, hc⟩
    cases Classical.em (G.cand u x) with
    | inl hu  => exact ih x ⟨hu, hc⟩
    | inr hnu => exact hs u v he ha x ⟨⟨hvx, hnu⟩, hc⟩

/-! ## Upward search (necessary frontier) -/

/-- Nodes the upward search can reach from ⊤, crossing accepted edges backwards. -/
inductive Up : ι → Prop
  | root : Up G.top
  | step {u v : ι} : Up v → G.edge u v → acc u v → Up u

/-- Sound for the upward search: accept only if the residual check `s ∧ ctx ⊨ (v → u)` holds. -/
def SoundUp : Prop :=
  ∀ u v, G.edge u v → acc u v → (fun x => s x ∧ ctx x) ⊑ (fun x => G.cand v x → G.cand u x)

/-- **Safety (Paper 1, Thm 23, necessary half).** Every node reached is necessary. -/
theorem up_sound (hs : SoundUp G acc s ctx) {u : ι} (hu : Up G acc u) :
    (fun x => s x ∧ ctx x) ⊑ G.cand u := by
  induction hu with
  | root => intro x _; exact G.top_spec x
  | @step u v _ he ha ih => intro x hsx; exact hs u v he ha x hsx (ih x hsx)

#print axioms down_sound   -- [propext, Classical.choice, Quot.sound]: Boolean reasoning
#print axioms up_sound     -- does not depend on any axioms: intuitionistic

/-! ## Asymmetric error: rejecting is always safe -/

/-- Shrinking the set of accepted edges preserves soundness. A wrongly rejected edge
    can only stop a search early; only a wrongly accepted edge can cost safety. -/
theorem sound_of_fewer {acc' : ι → ι → Prop} (sub : ∀ u v, acc' u v → acc u v)
    (hs : SoundDown G acc s ctx) : SoundDown G acc' s ctx :=
  fun u v he ha => hs u v he (sub u v ha)

/-- The oracle that rejects everything is sound, and useless: only ⊥ is reached. -/
theorem reject_all_sound : SoundDown G (fun _ _ => False) s ctx :=
  fun _ _ _ ha => ha.elim

/-! ## Tightness under a complete oracle (one direction of Thm 24)

Paper 1's graph is transitively closed with ⊥ as a universal root, so there is an
edge `⊥ → v` for every other candidate. A complete oracle then reaches every
sufficient candidate. (The graph still matters in practice: an edge check between
*neighbours* asks a much smaller question of the LLM than the check from ⊥.) -/

def CompleteDown : Prop :=
  ∀ u v, G.edge u v → (fun x => (G.cand v x ∧ ¬ G.cand u x) ∧ ctx x) ⊑ s → acc u v

theorem down_complete (hc : CompleteDown G acc s ctx)
    (hroot : ∀ v, v ≠ G.bot → G.edge G.bot v)
    {v : ι} (hsuf : (fun x => G.cand v x ∧ ctx x) ⊑ s) : Down G acc v := by
  cases Classical.em (v = G.bot) with
  | inl h => rw [h]; exact Down.root
  | inr h =>
    exact Down.step Down.root (hroot v h)
      (hc _ _ (hroot v h) (fun x ⟨⟨hv, _⟩, hx⟩ => hsuf x ⟨hv, hx⟩))

/-! ## The ambiguity residue is exactly where `s` is undetermined

`Amb = (⋀ F↑) ∧ ¬(⋁ F↓) ∧ ctx`. Outside `Amb` (and inside `ctx`), the frontiers
already decide `s`: it holds iff some sufficient-frontier candidate holds. -/

def Amb (Fd Fu : List ι) (x : σ) : Prop :=
  (∀ u ∈ Fu, G.cand u x) ∧ ¬ (∃ v ∈ Fd, G.cand v x) ∧ ctx x

theorem decided_outside_residue (Fd Fu : List ι)
    (hd : ∀ v ∈ Fd, (fun x => G.cand v x ∧ ctx x) ⊑ s)
    (hu : ∀ u ∈ Fu, (fun x => s x ∧ ctx x) ⊑ G.cand u)
    {x : σ} (hc : ctx x) (hn : ¬ Amb G ctx Fd Fu x) :
    s x ↔ ∃ v ∈ Fd, G.cand v x := by
  constructor
  · intro hs
    cases Classical.em (∃ v ∈ Fd, G.cand v x) with
    | inl h => exact h
    | inr h => exact absurd ⟨fun u hu' => hu u hu' x ⟨hs, hc⟩, h, hc⟩ hn
  · intro ⟨v, hv, hcv⟩
    exact hd v hv x ⟨hcv, hc⟩

end Prereq.Graduate.Frontier
