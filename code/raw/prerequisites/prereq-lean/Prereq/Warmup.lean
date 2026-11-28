/-
  Beginner lectures · Lecture 1 warm-up: formulas as filters on situations
  Everything is computed with `Bool`, so students can *see* each answer with `#eval`.
-/
namespace Prereq.Warmup

/-- A situation: three yes/no facts about a request to a payment service:
    (uses mTLS?, carries a JWT?, comes from an allow-listed IP?). -/
abbrev Situation := Bool × Bool × Bool

/-- All 2 × 2 × 2 = 8 situations. -/
def situations : List Situation :=
  [false, true].flatMap fun m => [false, true].flatMap fun j => [false, true].map fun i => (m, j, i)

#eval situations.length   -- 8

/-- A formula is a test that each situation passes or fails. -/
abbrev Formula := Situation → Bool

def tls     : Formula := fun (m, _, _) => m
def tls_jwt : Formula := fun (m, j, _) => m && j
def anyCred : Formula := fun (m, j, i) => m || j || i

/-- Which situations pass a formula? (its *models*) -/
def models (f : Formula) : List Situation := situations.filter f

#eval models tls_jwt   -- [(true, true, false), (true, true, true)]
#eval (models tls_jwt).length   -- 2
#eval (models tls).length       -- 4
#eval (models anyCred).length   -- 7

/-! ## Satisfiable, unsatisfiable, valid -/

def satisfiable (f : Formula) : Bool := situations.any f
def valid (f : Formula) : Bool := situations.all f

#eval satisfiable tls_jwt                          -- true
#eval satisfiable (fun (m, _, _) => m && !m)       -- false: no situation passes
#eval valid (fun (m, _, _) => m || !m)             -- true: every situation passes

/-! ## Truth table of implication: `p → q` is `!p || q` -/

#eval [(false, false), (false, true), (true, false), (true, true)].map
  fun (p, q) => (p, q, !p || q)
-- [(false, false, true), (false, true, true), (true, false, false), (true, true, true)]

/-! ## Checking "u entails v" by hunting for counterexamples

A counterexample is a situation that passes `u` but fails `v`.
`u` entails `v` exactly when there are none. -/

def counterexamples (u v : Formula) : List Situation :=
  situations.filter fun x => u x && !v x

#eval counterexamples tls_jwt tls   -- []: TLS_JWT entails TLS
#eval counterexamples tls tls_jwt   -- [(true, false, false), (true, false, true)]: it does not go back

end Prereq.Warmup
