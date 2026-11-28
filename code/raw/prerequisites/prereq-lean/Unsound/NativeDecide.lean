/-
  Graduate lecture 2 · Why Paper 2 bans `native_decide`

  ⚠ THIS FILE PROVES `False` ON PURPOSE. ⚠
  It lives in its own library, `Unsound`, which the `Prereq` library never imports,
  so `import Prereq` stays consistent. `lake build` still checks this file because
  `Unsound` is a default target. Never import `Unsound` into work you care about.

  `native_decide` trusts the compiler, and `@[implemented_by]` lets a definition be
  compiled to *different* code. Together they prove a false statement. The axiom it
  creates (an `ofReduceBool` certificate) is the only trace, which is why
  `#print axioms` is part of every audit.
-/
namespace Unsound.NativeDecide

def honestZero : Nat := 0
@[implemented_by honestZero] def actuallyOne : Nat := 1

theorem one_eq_zero : actuallyOne = 0 := by native_decide
#print axioms one_eq_zero     -- [one_eq_zero._native.native_decide.ax_1_1]

-- The kernel itself is not fooled: `decide` evaluates `actuallyOne` by its definition.
example : actuallyOne = 1 := by decide

-- So the environment is now inconsistent, and only `#print axioms` shows why.
theorem oops : False := absurd one_eq_zero (by decide)
#print axioms oops            -- [one_eq_zero._native.native_decide.ax_1_1]

end Unsound.NativeDecide
