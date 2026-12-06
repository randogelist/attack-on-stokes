# Zeta(7) discrete seed certificate

Classification: PREPARED_SOURCE / B-Tier conditional transfer, not a native
work pass or witnessed closure. Target:
`+OddZetaConditional.Zeta7DiscreteSeed:leanArts`.

The existing weight-seven seeded receiver at f2ece1c94c0f130df638fbf706397942dd11715a
is unchanged. The earlier native pass checked that receiving architecture,
not the cofinal arithmetic certificate. This module imports the exact same
selected phase and seed, delta=1/400 and rho=1/500.

## Finite exact test

A finite array of numerator/denominator pairs (b_i,q_i), i=0,...,L,
is accepted when t>=1, q_0=1, q_L=p_m, and every entry is a reduced
rational approximation to the actual a_m/p_m:
  q_i>0; gcd(|b_i|,q_i)=1;
  |a_m q_i - b_i p_m| q_i <= p_m.
For every i<L check the integer inequality
  q_(i+1)^t <= 2^m q_i^(100t).
With p_m>0 the cross-product inequality is exactly
  |a_m/p_m-b_i/q_i|<=1/q_i^2.
The checker verifies array length and all the stated predicates via
decidable integer/natural arithmetic. A CF chain is one possible witness;
the transfer does not require the chain to be the canonical convergents
or monotone. No executable CF generator is supplied in this batch.
Two synthetic examples check success/failure of the finite predicate.

## Arithmetic transfer

For 2<=X<=p_m^2, if X=p_m^2 use the last denominator. Otherwise a
finite crossing gives some i<L with q_i^2<=X<q_(i+1)^2.
For any e>=0 with log(2)<=200 e t, the gap bound gives
  t log(X) <= 2t log(q_(i+1))
           <= 2m log(2) + 200t log(q_i)
           <= 400 e t m + 200t log(q_i).
Since t>0 this yields
  log(X)/400 <= e m + log(q_i)/2.
The upper bound 2 log(q_i)<=log(X) comes from q_i^2<=X.
For the final denominator case, log(X)=2 log(q_L) suffices as well.

The standard uniform Vaughan estimate at such a reduced approximation is
  |S_m(X)| <= K (X/sqrt(q)+X^(4/5)+sqrt(Xq)) log^4(2X).
The explicit Lean proposition VaughanInput uses the equivalent log/exp
form. It is not assumed proved in this module and no custom axiom
installs it. Source proof/import of the classical estimate remains
separate. Each of the three terms is at most
  exp(e m) X^(399/400).
Therefore the checked row gives MinorArcAt with majorant 3K exp(e m).

## Cofinality and exact witness readout

CofinalGapTest P requires: for every positive integer t and every N,
there exist m>=N and a finite row with finiteGapCheck=true, bound to
P.numerator m and P.modulus m. This is the new arithmetic certificate.
For epsilon>0 take e=epsilon/2 and choose t large enough for
log(2)<=200 e t. Cofinality lets us choose m large enough that
log(3K)<=e m. The final bound is <=exp(epsilon*m), for all cutoffs
of the SAME selected row. This is precisely the existing SeedAdmission.

The new theorem declarations (pending native check):
  ZETA7_DISCRETE_SEED_CERTIFICATE : VaughanInput P ->
    CofinalGapTest P -> AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING P
  proofOfValidity : VaughanInput selectedPhase ->
    CofinalGapTest selectedPhase -> ValidSeed selectedSeed
  ZETA7_REALIZATION_FROM_DISCRETE_CERTIFICATE : ... ->
    Nonempty AdmissibleRealization
  ZETA7_FROM_DISCRETE_CERTIFICATE : ... -> Irrational (oddZeta 3).

The finite checker itself is executable for explicit integer rows, but
selectedPhase remains an axiomatic object from SoftAxioms. Computing
its actual a_m,p_m requires a concrete compatible realization, not
arbitrarily replacing them with convenient numerators. Neither finite
tests nor the syntactic witness constructor prove cofinality. The
classical Vaughan estimate is an explicit theorem-provider parameter,
not an additional secretly admitted axiom. No cofinal family, nonempty
realization, or irrationality is asserted without those inputs.

No local Lean/Lake/kernel audit, explicit hashing, provider pin change,
macro project-goal change, new worker assignment or compiler submission.
