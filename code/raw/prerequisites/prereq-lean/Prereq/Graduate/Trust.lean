/-
  Graduate lecture 2 · What the kernel certifies, and what it trusts
  Background for Paper 2 (Milikić, Đurić & Kunčak) and Paper 3 (Tekriwal et al.).
-/
import Prereq.Specs

namespace Prereq.Graduate.Trust

/-! ## 1. Definitional equality: what `rfl` can see

The kernel decides `a ≡ b` by β, δ, ι, ζ reduction, η, and proof irrelevance.
`Nat.add` recurses on its *second* argument, so `x + 0` reduces but `0 + x` does not. -/

example : (fun x : Nat => x + 0) = (fun x => x) := rfl            -- ι-reduction
example (h₁ h₂ : 2 + 2 = 4) : h₁ = h₂ := rfl                        -- proof irrelevance
example (f : Nat → Nat) : (fun x => f x) = f := rfl                 -- η

-- `0 + x` needs induction, hence a propositional proof and function extensionality:
theorem zero_add_fun : (fun x : Nat => 0 + x) = (fun x => x) :=
  funext Nat.zero_add

#print axioms zero_add_fun    -- [Quot.sound]   (funext is proved from quotients)

/-! ## 2. The three standard axioms, and what uses them -/

theorem uses_em (p : Prop) : p ∨ ¬ p := Classical.em p
#print axioms uses_em         -- [propext, Classical.choice, Quot.sound]

theorem uses_propext (p q : Prop) (h : p ↔ q) : p = q := propext h
#print axioms uses_propext    -- [propext]

/-! ## 3. Statement preservation (Paper 2's host check)

A refactored proof is accepted only if its *type* is unchanged. The kernel can check
this itself: the two types below are syntactically identical expressions. -/

example : type_of% @Prereq.Specs.rev_len_verbose = type_of% @Prereq.Specs.rev_len_short := rfl
example : type_of% @Prereq.Specs.rev_len_short = type_of% @Prereq.Specs.rev_len_term := rfl

/-! ## 4. Why Paper 2 bans `native_decide`

The demonstration proves `False`, so it is isolated in its own library:
`prereq-lean/Unsound/NativeDecide.lean`. Nothing in `Prereq` imports it. -/

/-! ## 5. The index lemma behind Paper 3's SPIRAL case

Mathlib's Kronecker product uses *paired* indices `(i₁, i₂)`; SPIRAL's Σ-SPL uses a
*flattened* index `i = i₁ * p + i₂`. Codex's proof hinged on converting between them. -/

theorem unflatten (i₁ i₂ p : Nat) (h : i₂ < p) :
    (i₁ * p + i₂) / p = i₁ ∧ (i₁ * p + i₂) % p = i₂ := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem flatten (i p : Nat) : (i / p) * p + i % p = i := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod i p

/-- Kronecker product on flattened indices: `(A ⊗ B)[i, j]` for a `p × q` factor `B`. -/
def kron {α : Type} [Mul α] (A B : Nat → Nat → α) (p q : Nat) (i j : Nat) : α :=
  A (i / p) (j / q) * B (i % p) (j % q)

theorem kron_paired {α : Type} [Mul α] (A B : Nat → Nat → α) {p q i₁ i₂ j₁ j₂ : Nat}
    (hi : i₂ < p) (hj : j₂ < q) :
    kron A B p q (i₁ * p + i₂) (j₁ * q + j₂) = A i₁ j₁ * B i₂ j₂ := by
  simp only [kron, (unflatten i₁ i₂ p hi).1, (unflatten i₁ i₂ p hi).2,
    (unflatten j₁ j₂ q hj).1, (unflatten j₁ j₂ q hj).2]

/-! ## 6. Sanity lemmas: a cheap defence against vacuity

Before trusting `theorem T (h : H x) : C x`, prove `∃ x, H x`. If that fails,
`T` is vacuous. This is the formal version of "check the hypotheses are satisfiable". -/

theorem looks_impressive (n : Nat) (h : n < 0) : n * n = 7 := by omega
theorem looks_impressive_is_vacuous : ¬ ∃ n : Nat, n < 0 := by
  intro ⟨n, h⟩; exact Nat.not_lt_zero n h

end Prereq.Graduate.Trust
