/-
  Prerequisites lecture · Part II: Orders, lattices and adjunctions
  Background for Paper 1 (Entailment Graphs, frontiers, the ambiguity residue).
-/
namespace Prereq.Order

/-! ## 1. Galois connections (adjunctions) between preorders

`l ⊣ r` means `l a ≤ b ↔ a ≤ r b` for all `a`, `b`.
Paper 1: the residual is the right adjoint of `∧`, and the co-residual is the left adjoint of `∨`.
Two familiar examples on `Nat` have the same shape. -/

/-- Division is the right adjoint of multiplication (for `k > 0`):
    `a * k ≤ b ↔ a ≤ b / k`. Compare: `r ∧ v ⊨ u ↔ r ⊨ (v → u)`. -/
example (a b k : Nat) (hk : 0 < k) : a * k ≤ b ↔ a ≤ b / k :=
  (Nat.le_div_iff_mul_le hk).symm

/-- Truncated subtraction is the left adjoint of addition:
    `a - k ≤ b ↔ a ≤ b + k`. Compare: `v ∧ ¬u ⊨ d ↔ v ⊨ u ∨ d`. -/
example (a b k : Nat) : a - k ≤ b ↔ a ≤ b + k := by
  omega

/-! ## 2. A tiny Entailment Graph you can compute with

We model the payment-service example of Paper 1 propositionally.
A *state* records three facts about a request: (mtls, jwt, ipok).
A *candidate formula* is a Boolean function on states. With finitely many states,
entailment is decidable by brute force, which is exactly what a SAT solver does cleverly. -/

abbrev State := Bool × Bool × Bool   -- (mtls, jwt, ipok)

def allStates : List State :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

#eval allStates.length   -- 8

abbrev Formula := State → Bool

def mtls : Formula := fun (m, _, _) => m
def jwt  : Formula := fun (_, j, _) => j
def ipok : Formula := fun (_, _, i) => i

/-- `u ⊨ v` iff no state satisfies `u` but not `v`. -/
def entails (u v : Formula) : Bool := allStates.all fun x => !(u x) || v x
def equiv (u v : Formula) : Bool := entails u v && entails v u
def satisfiable (u : Formula) : Bool := allStates.any u

/-- The candidate pool (Paper 1, Section 2, propositional reading). -/
def pool : List (String × Formula) :=
  [ ("TLS_JWT", fun x => mtls x && jwt x),
    ("TLS_IP",  fun x => mtls x && ipok x),
    ("TLS",     mtls),
    ("CRED",    fun x => mtls x || jwt x || ipok x) ]

/-- The edges of the (transitively closed) Entailment Graph: strict entailments. -/
def edges : List (String × String) :=
  pool.flatMap fun (n₁, u) => pool.filterMap fun (n₂, v) =>
    if entails u v && !entails v u then some (n₁, n₂) else none

#eval edges
-- [("TLS_JWT", "TLS"), ("TLS_JWT", "CRED"), ("TLS_IP", "TLS"), ("TLS_IP", "CRED"), ("TLS", "CRED")]

/-- Sufficient frontier (Lemma 11): the weakest candidates `w` with `w ∧ ctx ⊨ s`. -/
def sufficientFrontier (s ctx : Formula) : List String :=
  let suff := pool.filter fun (_, w) => entails (fun x => w x && ctx x) s
  suff.filterMap fun (n, w) =>
    -- keep `w` unless some other sufficient candidate is strictly weaker
    if suff.any (fun (_, w') => entails w w' && !entails w' w) then none else some n

/-- Necessary frontier: the strongest candidates `w` with `s ∧ ctx ⊨ w`. -/
def necessaryFrontier (s ctx : Formula) : List String :=
  let nec := pool.filter fun (_, w) => entails (fun x => s x && ctx x) w
  nec.filterMap fun (n, w) =>
    if nec.any (fun (_, w') => entails w' w && !entails w w') then none else some n

/-! ### Application 2 (defense in depth): the intent is "mTLS plus *some* second layer".
We pretend we know the intent formally, so that we can watch the frontiers bracket it. -/

def intentDefense : Formula := fun x => mtls x && (jwt x || ipok x)
def noContext : Formula := fun _ => true

#eval sufficientFrontier intentDefense noContext   -- ["TLS_JWT", "TLS_IP"]
#eval necessaryFrontier  intentDefense noContext   -- ["TLS"]

/-- Ambiguity residue: `(⋀ necessary) ∧ ¬(⋁ sufficient) ∧ ctx`. -/
def residue (s ctx : Formula) : Formula := fun x =>
  let suf := (pool.filter fun (n, _) => n ∈ sufficientFrontier s ctx).any (fun (_, w) => w x)
  let nec := (pool.filter fun (n, _) => n ∈ necessaryFrontier s ctx).all (fun (_, w) => w x)
  nec && !suf && ctx x

-- The frontiers do not meet, so something is left undetermined:
#eval satisfiable (residue intentDefense noContext)   -- true
#eval allStates.filter (residue intentDefense noContext)
-- [(true, false, false)]: mTLS with neither JWT nor allowlist. This is the paper's
-- residue TLS ∧ ¬JWT ∧ ¬IP, i.e. "does some *other* second layer count?"

-- Note: propositionally, `intentDefense` *is* TLS_JWT ∨ TLS_IP, so the pool covers
-- it disjunctively (Definition 28) and the *sufficient* side recovers it exactly
-- (Theorem 29). The residue measures the gap between the two frontiers, not the
-- gap between a frontier and the intent.

/-! ### Application 1 (PCI-DSS): the context forces payment-scope authorization. -/

def intentPCI : Formula := fun x => mtls x && jwt x
def ctxOpenNetwork : Formula := fun x => !ipok x      -- no allowlist covers traffic

#eval sufficientFrontier intentPCI ctxOpenNetwork
-- ["TLS_JWT", "TLS_IP"]: TLS_IP is *vacuously* sufficient, because it contradicts the context (Remark 12)
#eval necessaryFrontier  intentPCI ctxOpenNetwork     -- ["TLS_JWT"]
#eval satisfiable (residue intentPCI ctxOpenNetwork)  -- false: fully disambiguated

end Prereq.Order
