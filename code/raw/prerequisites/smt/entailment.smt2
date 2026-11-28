; Prerequisites lecture, Part III-b: deciding entailment with an SMT solver.
; Run with   z3 entailment.smt2   or   cvc5 entailment.smt2
; Checked with Z3 5.4.1 (pip package z3-solver): output is  unsat / sat + model / sat
;
; To check  u |= v  we ask whether  u /\ not v  is satisfiable.
;   unsat  -> the entailment holds (no counterexample exists)
;   sat    -> the solver can print a counterexample (a model)
;
; Vocabulary from Paper 1, Section 2: requests to a payment service.

(set-logic ALL)
(set-option :produce-models true)

(declare-sort Req 0)                 ; an abstract type of requests
(declare-fun P    (Req) Bool)        ; r is a request to the payment service
(declare-fun mtls (Req) Bool)        ; r uses mutual TLS
(declare-fun jwt  (Req) Bool)        ; r carries a payment-scope JWT

(define-fun TLS     () Bool (forall ((r Req)) (=> (P r) (mtls r))))
(define-fun JWT     () Bool (forall ((r Req)) (=> (P r) (jwt r))))
(define-fun TLS_JWT () Bool (and TLS JWT))

; 1. Does TLS_JWT entail TLS?   Expected: unsat (yes, it does).
(push 1)
(assert TLS_JWT)
(assert (not TLS))
(check-sat)
(pop 1)

; 2. Does TLS entail TLS_JWT?   Expected: sat (no), with a counterexample model:
;    some payment request that uses mTLS but has no JWT.
;    Z3 5.4.1 finds a one-element universe {Req!val!0} with
;    P = true, mtls = true, jwt = false.
(push 1)
(assert TLS)
(assert (not TLS_JWT))
(check-sat)
(get-model)
(pop 1)

; 3. The co-residual of the edge TLS_JWT -> TLS is  TLS /\ not TLS_JWT.
;    It is satisfiable, so the edge is strict (the two candidates are not equivalent).
(push 1)
(assert (and TLS (not TLS_JWT)))
(check-sat)
(pop 1)
