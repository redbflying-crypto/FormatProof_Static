"""Graduate lecture 1: build an Entailment Graph and run both frontier searches with Z3.

Run:  python eg_build.py        (needs the pip package z3-solver; checked with Z3 5.4.1)

The candidates are first-order: requests form an uninterpreted sort, and each
candidate quantifies over all payment requests. Paper 1 uses cvc5 in the same way
to build the graph, and an LLM as the oracle. Here a *formal stand-in* for the
intent lets the solver play a sound and complete oracle, so the output can be
checked by hand.

Output with Z3 5.4.1:
  strict edges : [('TLS', 'ANY'), ('TLS_IP', 'ANY'), ('TLS_IP', 'TLS'), ('TLS_JWT', 'ANY'), ('TLS_JWT', 'TLS')]
  Hasse edges  : [('TLS', 'ANY'), ('TLS_IP', 'TLS'), ('TLS_JWT', 'TLS')]
  solver calls to build the graph: 17
  sufficient frontier F_down: ['TLS_IP', 'TLS_JWT']
  necessary frontier  F_up  : ['TLS']
  oracle calls for both searches: 8
  Amb                 : sat
  Amb and intent      : sat
  Amb and not intent  : sat
  a model of Amb that satisfies the intent, with 2 requests:
     Req!val!1 {'P': True, 'mtls': True, 'jwt': False, 'ip': True}
     Req!val!0 {'P': True, 'mtls': True, 'jwt': True, 'ip': False}

The last model is the first-order twist: each request has *a* second layer, but
not the same one, so the intent holds while neither TLS_JWT nor TLS_IP does.
"""
from itertools import permutations

from z3 import (And, BoolSort, Const, DeclareSort, ForAll, Function, Implies,
                Not, Or, Solver, sat, unsat)

Req = DeclareSort("Req")
P, mtls, jwt, ip = (Function(n, Req, BoolSort()) for n in ("P", "mtls", "jwt", "ip"))
r = Const("r", Req)


def every(f):
    """Every payment request r satisfies f(r)."""
    return ForAll([r], Implies(P(r), f(r)))


TLS = every(mtls)
cands = {
    "TLS_JWT": And(TLS, every(jwt)),
    "TLS_IP": And(TLS, every(ip)),
    "TLS": TLS,
    "ANY": every(lambda x: Or(mtls(x), jwt(x), ip(x))),
}
calls = 0


def holds(f):
    """Validity check: f is valid iff Not(f) is unsat."""
    global calls
    calls += 1
    s = Solver()
    s.add(Not(f))
    res = s.check()
    assert res in (sat, unsat), res
    return res == unsat


def entails(a, b):
    return holds(Implies(a, b))


# 1. The graph: strict entailments, then the Hasse diagram (transitive reduction).
names = list(cands)
strict = {(a, b) for a, b in permutations(names, 2)
          if entails(cands[a], cands[b]) and not entails(cands[b], cands[a])}
hasse = {(a, b) for (a, b) in strict
         if not any((a, c) in strict and (c, b) in strict for c in names)}
print("strict edges :", sorted(strict))
print("Hasse edges  :", sorted(hasse))
print("solver calls to build the graph:", calls)

# 2. A formal stand-in for the defence-in-depth intent:
#    every payment request uses mTLS *and* some second layer (JWT or IP).
intent = every(lambda x: And(mtls(x), Or(jwt(x), ip(x))))
ctx = True

# Downward search from bottom: the edge bottom -> v is checked with v itself
# (its co-residual against False); an edge u -> v with the co-residual v /\ not u.
minimal = [v for v in names if not any((w, v) in hasse for w in names)]
maximal = [v for v in names if not any((v, w) in hasse for w in names)]
calls = 0
down = {v for v in minimal if entails(And(cands[v], ctx), intent)}
frontier = list(down)
while frontier:
    u = frontier.pop()
    for (a, v) in sorted(hasse):
        if a == u and v not in down and entails(And(cands[v], Not(cands[u]), ctx), intent):
            down.add(v)
            frontier.append(v)
F_down = sorted(v for v in down if not any((v, w) in hasse and w in down for w in names))

# Upward search from top: the edge u -> top is checked with u; an edge u -> v
# (crossed backwards) with the residual v -> u.
up = {u for u in maximal if entails(And(intent, ctx), cands[u])}
frontier = list(up)
while frontier:
    v = frontier.pop()
    for (u, b) in sorted(hasse):
        if b == v and u not in up and entails(And(intent, ctx), Implies(cands[v], cands[u])):
            up.add(u)
            frontier.append(u)
F_up = sorted(u for u in up if not any((w, u) in hasse and w in up for w in names))
print("sufficient frontier F_down:", F_down)
print("necessary frontier  F_up  :", F_up)
print("oracle calls for both searches:", calls)

# 3. The ambiguity residue and what it contains.
amb = And(*[cands[u] for u in F_up], Not(Or(*[cands[v] for v in F_down])), ctx)
for label, extra in (("Amb", True), ("Amb and intent", intent), ("Amb and not intent", Not(intent))):
    s = Solver()
    s.add(amb, extra)
    print(f"{label:20s}:", s.check())

s = Solver()
s.add(amb, intent)
s.check()
m = s.model()
univ = m.get_universe(Req)
print("a model of Amb that satisfies the intent, with", len(univ), "requests:")
for e in univ:
    print("  ", e, {f.name(): m.eval(f(e), model_completion=True) for f in (P, mtls, jwt, ip)})
