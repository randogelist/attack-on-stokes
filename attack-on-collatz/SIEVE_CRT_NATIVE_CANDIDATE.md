# CRT row-count source construction

The new SieveCRT module keeps the earlier explicit sieve weights and exact
energy budget. For any positive M and residue s<M, the map n -> n/M is
injective on the literal interval residue class and takes values in
range(X/M+1). Conversely take a=s when s>0, a=M when s=0. The map
k -> M*k+a injects range(X/M) into the interval residue class. Thus
its cardinality lies between floor(X/M) and floor(X/M)+1. Casting
the division-with-remainder identity gives an absolute error at most 1.

For q=2^t and d,e in the odd-squarefree support, l=lcm(d,e) divides d*e,
hence is odd. The canonical Nat.chineseRemainder representative of
(r mod q, 0 mod l) identifies the two sieve conditions with one residue
modulo q*l. Its cardinality is the row count in FiniteSquareSieve.

native_dyadicClassCount_le_square_budget now supplies a proof body for
the finite square-sieve estimate without the former energy or CRT
hypotheses. The harmonic lower bound and scalar cutoff absorption
remain to be implemented.

These are uncompiled source candidates. No new axiom, sorry, admit,
local Lean/Lake/kernel run, final certification, or CI polling.
The E04 R5 request is bound to the earlier commit and not this module.
