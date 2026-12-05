# Grand RH: explicit prime–Laguerre truncation

Prepared mathematical and Lean source development; no matching native pass
is claimed. The existing active AAUR request remains unchanged.

For x>=0 the finite coefficient definition implies
 |L_k^(1)(x)| <= L_k^(1)(-x).
The Laguerre generating function with r=1/5 gives the nonnegative sum
 sum_{l>=0} r^l L_l^(1)(-x)=(1-r)^(-2) exp(rx/(1-r)).
Therefore
 |L_k^(1)(5 log n)| <= (25/16) 5^k n^(5/4)  (n>=2).
With the frozen cutoff floor(exp(4k)), each omitted n>=2 satisfies
 n>exp(4k), hence n^(-1/2)<=exp(-2k).
For W_n=|Lambda_pi(n)|/n^(5/4) this implies
 |primeLaguerreTerm(k,n)| <= (25/16) (5/e^2)^k W_n
                         <= (25/16) (677/1000)^k W_n.
The n<2 terms are zero in fullPrimeTerm.
Under absolute convergence of the Euler logarithmic derivative at
sigma=5/4 and the exact PrimeLaguerreIdentity, the total Taylor error is
 |c_k-T_k| <= (125/16) (677/1000)^k sum_{n>=2} W_n.
The factor 5 is the existing Cayley derivative factor. This is a
standard absolute convergence estimate, not the unresolved RH-level
cancellation of the finite arithmetic statistic.

GrandRHPrimeTail formalizes the finite-head removal and majorant-to-tail
implication using HasSum and its norm bound. It states the actual weight
and actual omitted-term envelope. Formal proofs of the scalar Laguerre
generating-series estimate, cutoff inequality, Euler-product identity,
and absolute moment summability for concrete universal automorphic data
remain external. Thus ExponentialTail is derived from these named inputs,
not asserted without premises.

The HVR receiving capstone remains conditional on the actual automorphic
HVR transfer, Taylor pole obstruction, completed normalization and exact
coverage. Neither RH nor Grand RH is assumed as a new custom axiom.
The existing prepared audit target will include the two new checks;
the active compiler request is pinned to its earlier revision and is
not overwritten or duplicated in this development step.
