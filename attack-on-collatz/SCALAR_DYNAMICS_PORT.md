# Scalar dynamical absorption — 2026-12-05

Status: B-Tier derivation and uncompiled Lean source candidate.
No theorem proof status or compiler pass is asserted.

Select u = floor(log_(2^100) X) by the natural-number logarithm.
Then 2^(100u)<=X<2^(100(u+1)) and L=log X<=100(u+1).
For large X the common logarithmic frame gives L>=2 and log L>=1.
Write U=u+1, D=2^u, P=pi(X) and B=scaleBarrier(X,u).

The literal finite scale ensures (B+2)D<=5X. The existing prime
count lower bound P>=cX/log(2X) and log(2X)<=2L yield

  (B+2)/P <= 10 L/(c D) <= 1000 U/(c D).

The elementary inequality U^2<=4D follows by induction. Hence this
term is at most 4000/(c U) <= 400000/(c L).

For the 50u-step heavy prefix, the exact expression is
(1/2)q^u, q=3^50/(2^30 2^50)<2/3. Bernoulli's elementary
inequality (3/2)^u>=1+u/2 implies
(1/2)q^u<=1/U<=100/L.

For H=windowLength(X), H<=2L^4 and
1+log(2+H)<=7log L. Thus
  coalescenceRate(u,H) <= sqrt(700)*sqrt(log L/L).

Since 1/L<=rate(X), all the terms of the existing dynamicsBudget
are bounded by A*rate(X) for A=400000/c+100C+CK sqrt(700).
This constructs the DynamicsScaleAbsorption proof candidate.

The new capstone AHVRPNT_COLLATZ_TOTAL_VARIATION_scalar_native
has neither scalar absorption nor general adapter premise.
It retains six explicit inputs: actual RH, the quantitative
2026 arXiv coalescence specialization, PrimeResidueUpper,
PrimeCountLower, SelbergFromRH, ChebyshevFromRH.

The mathematical endpoint remains conditional. In particular
the historical AHVRPNT sharp reconstruction is not an RH proof,
and this package does not prove natural-density almost-boundedness
or full Collatz closure. Neither the literature adapter nor the
native compilation of this candidate is certified. No new
global axiom, sorry, admit, Lean execution, kernel audit or
explicit hashing is introduced by this source batch.
