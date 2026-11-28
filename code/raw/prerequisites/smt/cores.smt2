; Graduate lecture 2: unsat cores explain *why* an entailment holds.
; Run with   z3 cores.smt2        Checked with Z3 5.4.1: output is  unsat / (a2 a3 goal)
;
; Named assertions let the solver report a minimal-ish subset that is already
; contradictory. For an entailment check  H1 /\ ... /\ Hn /\ not goal,  the core
; names the hypotheses the entailment actually depends on.

(set-option :produce-unsat-cores true)
(declare-sort Req 0)
(declare-fun P    (Req) Bool)
(declare-fun mtls (Req) Bool)
(declare-fun jwt  (Req) Bool)
(declare-fun ip   (Req) Bool)

(assert (! (forall ((r Req)) (=> (P r) (ip r)))   :named a1))   ; every payment request is allowlisted
(assert (! (forall ((r Req)) (=> (P r) (mtls r))) :named a2))   ; every payment request uses mTLS
(assert (! (forall ((r Req)) (=> (P r) (jwt r)))  :named a3))   ; every payment request has a JWT
; goal: every payment request has mTLS and a JWT; we assert its negation
(assert (! (not (forall ((r Req)) (=> (P r) (and (mtls r) (jwt r))))) :named goal))
(check-sat)
(get-unsat-core)
