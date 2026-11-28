/-
  Graduate lecture 1 · The algebra behind Paper 1 (Acar & Goldweber, *Safe Autoformalization*)

  * Galois connections stated for raw preorders (core Lean, no Mathlib).
  * Residual and co-residual as adjoints, with their "weakest" / "strongest" characterisations.
  * Why the co-residual is genuinely classical: it is equivalent to excluded middle,
    and it fails in the three-element Heyting chain.
-/
namespace Prereq.Graduate.Algebra

/-! ## 1. Galois connections between preorders -/

/-- `l ⊣ u`: `l a ≤ b ↔ a ≤ u b`. Stated for arbitrary relations so that no
    order-theory library is needed. -/
def GaloisConnection {α β : Type} (leA : α → α → Prop) (leB : β → β → Prop)
    (l : α → β) (u : β → α) : Prop :=
  ∀ a b, leB (l a) b ↔ leA a (u b)

section
variable {α β : Type} {leA : α → α → Prop} {leB : β → β → Prop} {l : α → β} {u : β → α}

/-- Unit: `a ≤ u (l a)`. -/
theorem GaloisConnection.unit (gc : GaloisConnection leA leB l u)
    (reflB : ∀ b, leB b b) (a : α) : leA a (u (l a)) :=
  (gc a (l a)).mp (reflB _)

/-- Counit: `l (u b) ≤ b`. -/
theorem GaloisConnection.counit (gc : GaloisConnection leA leB l u)
    (reflA : ∀ a, leA a a) (b : β) : leB (l (u b)) b :=
  (gc (u b) b).mpr (reflA _)

/-- The left adjoint is monotone. -/
theorem GaloisConnection.monotone_l (gc : GaloisConnection leA leB l u)
    (reflB : ∀ b, leB b b) (transA : ∀ x y z, leA x y → leA y z → leA x z)
    {a a' : α} (h : leA a a') : leB (l a) (l a') :=
  (gc a (l a')).mpr (transA _ _ _ h (gc.unit reflB a'))

end

/-! ## 2. Formulas over a state space, ordered by entailment -/

variable {σ : Type}

def Entails (u v : σ → Prop) : Prop := ∀ x, u x → v x
scoped infix:50 " ⊑ " => Entails

def Equiv (u v : σ → Prop) : Prop := u ⊑ v ∧ v ⊑ u
scoped infix:50 " ≅ " => Equiv

/-- Residual adjunction: `(· ∧ v) ⊣ (v ⇒ ·)`. Intuitionistic. -/
theorem residual_gc (v : σ → Prop) :
    GaloisConnection Entails Entails (fun r x => r x ∧ v x) (fun w x => v x → w x) :=
  fun _ _ => ⟨fun h x hr hv => h x ⟨hr, hv⟩, fun h x ⟨hr, hv⟩ => h x hr hv⟩

/-- Co-residual adjunction: `(· ∧ ¬u) ⊣ (u ∨ ·)`. Classical. -/
theorem coresidual_gc (u : σ → Prop) :
    GaloisConnection Entails Entails (fun v x => v x ∧ ¬ u x) (fun d x => u x ∨ d x) := by
  intro v d
  constructor
  · intro h x hv
    cases Classical.em (u x) with
    | inl hu  => exact Or.inl hu
    | inr hnu => exact Or.inr (h x ⟨hv, hnu⟩)
  · intro h x ⟨hv, hnu⟩
    cases h x hv with
    | inl hu => exact absurd hu hnu
    | inr hd => exact hd

/-- On an edge `u ⊑ v`, the residual `v ⇒ u` restores `u` by conjunction ... -/
theorem residual_restores {u v : σ → Prop} (huv : u ⊑ v) :
    (fun x => v x ∧ (v x → u x)) ≅ u :=
  ⟨fun _ ⟨hv, hvu⟩ => hvu hv, fun x hu => ⟨huv x hu, fun _ => hu⟩⟩

/-- ... and it is the *weakest* formula that does so. -/
theorem residual_weakest {u v r : σ → Prop} (hr : (fun x => v x ∧ r x) ≅ u) :
    r ⊑ (fun x => v x → u x) :=
  fun x hrx hv => hr.1 x ⟨hv, hrx⟩

/-- On an edge `u ⊑ v`, the co-residual `v ∧ ¬u` restores `v` by disjunction ... -/
theorem coresidual_restores {u v : σ → Prop} (huv : u ⊑ v) :
    (fun x => u x ∨ (v x ∧ ¬ u x)) ≅ v := by
  constructor
  · intro x h
    cases h with
    | inl hu => exact huv x hu
    | inr h  => exact h.1
  · intro x hv
    cases Classical.em (u x) with
    | inl hu  => exact Or.inl hu
    | inr hnu => exact Or.inr ⟨hv, hnu⟩

/-- ... and it is the *strongest* formula that does so. -/
theorem coresidual_strongest {u v d : σ → Prop} (hd : (fun x => u x ∨ d x) ≅ v) :
    (fun x => v x ∧ ¬ u x) ⊑ d := by
  intro x ⟨hv, hnu⟩
  cases hd.2 x hv with
  | inl hu => exact absurd hu hnu
  | inr h  => exact h

#print axioms residual_weakest      -- does not depend on any axioms
#print axioms coresidual_restores   -- [propext, Classical.choice, Quot.sound]

/-! ## 3. The co-residual decomposition *is* excluded middle

This is why Paper 1's downward search needs a Boolean algebra while the upward
search is sound in any Heyting algebra. Note the proof uses no axioms. -/

theorem coresidual_decomp_iff_em :
    (∀ u v : Prop, (u → v) → (v ↔ u ∨ (v ∧ ¬ u))) ↔ (∀ p : Prop, p ∨ ¬ p) := by
  constructor
  · intro h p
    have := (h p True (fun _ => trivial)).mp trivial
    cases this with
    | inl hp => exact Or.inl hp
    | inr h' => exact Or.inr h'.2
  · intro em u v huv
    constructor
    · intro hv
      cases em u with
      | inl hu  => exact Or.inl hu
      | inr hnu => exact Or.inr ⟨hv, hnu⟩
    · intro h
      cases h with
      | inl hu => exact huv hu
      | inr h  => exact h.1

#print axioms coresidual_decomp_iff_em   -- does not depend on any axioms

/-! ## 4. A concrete Heyting algebra where the co-residual fails

The chain `⊥ < ½ < ⊤` is a Heyting algebra (every finite distributive lattice is).
Its pseudo-complement `¬½ = ⊥` is not a Boolean complement. -/

inductive Three | bot | mid | top
  deriving DecidableEq, Repr

namespace Three

def rank : Three → Nat
  | bot => 0 | mid => 1 | top => 2

def le (a b : Three) : Bool := decide (a.rank ≤ b.rank)
def inf (a b : Three) : Three := if a.le b then a else b
def sup (a b : Three) : Three := if a.le b then b else a
/-- Heyting implication: the largest `c` with `c ∧ a ≤ b`. -/
def himp (a b : Three) : Three := if a.le b then top else b
/-- Pseudo-complement `¬a = a ⇒ ⊥`. -/
def neg (a : Three) : Three := himp a bot
/-- Co-Heyting difference: the smallest `d` with `a ≤ b ∨ d`. -/
def sdiff (a b : Three) : Three := if a.le b then bot else a

def all : List Three := [bot, mid, top]

/-- The Heyting adjunction `c ∧ a ≤ b ↔ c ≤ (a ⇒ b)` holds for all 27 triples. -/
theorem heyting_adjunction :
    (all.all fun a => all.all fun b => all.all fun c =>
      (inf c a).le b == c.le (himp a b)) = true := by decide

/-- The co-Heyting adjunction `a \ b ≤ d ↔ a ≤ b ∨ d` also holds. -/
theorem coheyting_adjunction :
    (all.all fun a => all.all fun b => all.all fun d =>
      (sdiff a b).le d == a.le (sup b d)) = true := by decide

/-- Excluded middle fails: `½ ∨ ¬½ = ½ ≠ ⊤`. -/
theorem no_em : sup mid (neg mid) = mid := by decide

/-- Paper 1's co-residual formula `v ∧ ¬u` fails on the edge `½ ≤ ⊤`:
    `u ∨ (v ∧ ¬u) = ½ ≠ ⊤ = v`. -/
theorem coresidual_formula_fails : sup mid (inf top (neg mid)) = mid := by decide

/-- The residual formula `v ⇒ u` still works on the same edge: `v ∧ (v ⇒ u) = u`. -/
theorem residual_formula_works : inf top (himp top mid) = mid := by decide

/-- The co-Heyting difference is the "right" co-residual, but it differs from `v ∧ ¬u`. -/
theorem sdiff_vs_formula : sdiff top mid = top ∧ inf top (neg mid) = bot := by decide

end Three
end Prereq.Graduate.Algebra
