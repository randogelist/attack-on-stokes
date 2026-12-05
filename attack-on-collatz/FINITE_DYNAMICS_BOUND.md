# Finite dynamical frontier bound (2026-12-05)

Status: B-Tier derivation and uncompiled Lean source candidates.
The E04 request collatz-frontier-native-finite-009f3c8-e04-r1 remains
bound to its earlier exact commit and module; its result has not been
observed. No duplicate CI request, native execution here, or promotion
of evidence.

## Improved one-sided coupling

Let T be the shortcut map, mu the minimum of the actual infinite orbit.
If two trajectories meet at time a, both prefixes before a are above M,
and the first trajectory has some finite iterate at most M, their minima
are equal. Indeed the first minimum belongs to the common tail and is
at most M; the second prefix cannot reduce it. A second contracting
prefix is unnecessary.

## Exact finite scale

For positive u choose t=u, j=5u and long prefix length 10j=50u. Assume
2^(100u) <= X. Put B = floor((X+2^(50u))/2^u)+1.
The elementary numerical inequality 4*3^30 <= 2^50 implies

    2^u * 3^(30u) * (X+2^(50u)) <= 2^(50u) * B.

For p>B, p<=X and oddCount(50u,p)<=30u, the affine bound gives
2^u T^(50u)(p)<=B<p. Every prefix of p and p+d through time u
is therefore above the barrier M=T^(50u)(p). Balanced coalescence
by time u implies equal actual minima. Thus the failure event is
contained in the union of exactly three sets:

1. p<=B;
2. p in the heavy-prefix residues modulo 2^(50u);
3. p in the noncoalescence residues modulo 2^u for the shift d.

No residue translation for a second heavy event is required.

The parity moment bounds the second residue fraction by
(1/2)(59049/65536)^(5u). Both moduli have square <= X, so the
PrimeResidueUpper (Brun–Titchmarsh) input applies. Coalescence2026
bounds the third fraction for d<=H. Averaging over all such shifts yields

    disagreement(X,H)
    <= (B+2)/pi(X)
       + (C/2)(59049/65536)^(5u)
       + CK sqrt((1+log(2+H))/(u+1)).

C and K are fixed constants from the sieve and coalescence hypotheses.
The Lean budget uses an equal raw-power form for the heavy term.

## Elementary asymptotic remainder

Choose u=floor(log_2 X/100), H=1+ceil((log X)^4). Then u grows
proportionally to log X and 2^(100u)<=X. Using the prime count lower
bound pi(X) >= c X/log(2X):

* B <= 2X/2^u+1, so (B+2)/pi(X) = O(log X X^(-1/100)).
* The heavy term is O(X^(-eta)) for
  eta = log(65536/59049)/(20 log 2)>0.
* The third term is O(sqrt(log log X/log X)).

Both power-saving terms are smaller than the final rate. This gives
the scalar DynamicsScaleAbsorption B-Tier estimate; its Lean proof is
not included in this batch. The remaining dynamical literature premise
is the exact residue specialization of Petojevic–Tamura,
arXiv:2611.39424v1 (29 November 2026). The abstract confirms the
coalescence rate; the full source proof has not been independently
audited. Its periodicity is still an explicit premise.

## Endpoints

- DynamicsFinite: one-sided minimum coupling; three-part cover;
  exact averaging; integer scale condition; finite budget inequality.
- DynamicsClosure: reduce ShiftDisagreementControl and DynamicsAdapter
  to a purely scalar absorption statement.
- AHVRPNT_COLLATZ_TOTAL_VARIATION_finite_dynamics: receiving theorem
  still conditional on explicit RH, coalescence, sieve/count,
  Selberg/Chebyshev adapters, scalar absorption and arithmetic smoothing.
  The AHVRPNT-to-RH bridge is not supplied.

No Mazur or universal-Collatz premise, and no new global axiom.
