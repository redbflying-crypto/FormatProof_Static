/-
  Prerequisites lecture · Part III: What a proof assistant does and does not certify
  Background for Paper 2 (proof refactoring) and Paper 3 (specification drift).
-/
namespace Prereq.Specs

def sumTo : Nat → Nat
  | 0     => 0
  | n + 1 => (n + 1) + sumTo n

#eval sumTo 10   -- 55

/-! ## 1. Three statements, all of which Lean accepts

Only the first one says what Gauss's formula says. -/

/-- Faithful: the closed form. -/
theorem sumTo_closed (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo, Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- Weakened: true, but it no longer pins down `sumTo`. -/
theorem sumTo_le (n : Nat) : sumTo n ≤ n * n + n := by
  have := sumTo_closed n
  simp only [Nat.mul_add, Nat.mul_one] at this
  omega

/-- Vacuous: the hypothesis can never hold, so the conclusion is irrelevant. -/
theorem sumTo_wrong (n : Nat) (h : n + 1 = 0) : sumTo n = 42 := by
  omega

/-! ## 2. Specification drift: the hypothesis *is* the hard part

An agent rewarded only for "it compiles" can move the hard step into the hypotheses.
Paper 3 saw exactly this when Claude added an inequality that should have been proved. -/

theorem drifted (a b : Nat) (key : a * b ≤ a * b + b) : a * b ≤ (a + 1) * b := by
  rw [Nat.add_mul, Nat.one_mul]
  exact key

-- The honest version proves the key step instead of assuming it:
theorem honest (a b : Nat) : a * b ≤ (a + 1) * b := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.le_add_right _ _

/-! ## 3. `sorry`, axioms, and `#print axioms`

`#print axioms` lists everything a theorem ultimately trusts.
A "faithful sorry" (Paper 3) is an honest statement with a visible hole.
Paper 2 bans `sorry`, extra axioms and `native_decide` outright.
The `sorry` below is intentional; Lean warns "declaration uses 'sorry'". -/

theorem faithful_but_unfinished (n : Nat) : sumTo n ≤ n * n := by
  sorry

#print axioms faithful_but_unfinished   -- depends on axioms: [sorryAx]   ← the hole is visible
#print axioms honest                     -- depends on axioms: [propext]
#print axioms sumTo_closed               -- depends on axioms: [propext, Quot.sound]
-- `propext` and `Quot.sound` are Lean's standard axioms; `sorryAx` is the red flag.

-- `decide` asks the *kernel* to evaluate; `native_decide` trusts compiled code.
example : sumTo 100 = 5050 := by decide
theorem big_native : sumTo 2000 = 2001000 := by native_decide
#print axioms big_native
-- depends on axioms: [big_native._native.native_decide.ax_1_1]
-- An auxiliary axiom asserting that the *compiled* evaluation was right:
-- the compiler has joined the trusted base, so the kernel no longer checks everything.

/-! ## 4. Refactoring keeps the statement and changes the proof (Paper 2)

Both proofs below are checked by the same kernel against the same statement.
Paper 2's score rewards fewer proof tokens and fewer *heartbeats* (elaboration work)
while requiring the proof to pass on every listed Lean version. -/

theorem rev_len_verbose (xs : List Nat) : xs.reverse.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons]
    rw [List.length_append]
    rw [ih]
    rfl

theorem rev_len_short (xs : List Nat) : xs.reverse.length = xs.length := by
  simp

theorem rev_len_term (xs : List Nat) : xs.reverse.length = xs.length :=
  List.length_reverse ..

end Prereq.Specs
