# Attack on Zeta — conditional odd-zeta irrationality

Status: the full zeta(7) carry and residue characterization has matching
native work passes on assigned workers 07 and 08 at source
`ea4fe039258c43e48b7b57c83ca1645e03571297`. Cofinal arithmetic success and
unconditional irrationality remain open. Native work checks are separate
from final certification and production dual admission.

## Zeta(3): admitted asymptotic edges and bridges

The actual reciprocal-cube determinant route now has a constructed
all-order strict enclosure and a dependency-ordered asymptotic spine.
The user-assigned native workers 03 and 04 have matching intermediate
work passes for all four independent edges and all five bridges.

- The constructed beta optimizer and matrix comparison prove
  `1/((n+1)^2(n+2)^2) < zeta(3)-r_n < 1/(n^2(n+1)^2)` for every n>=1.
  The enclosure is no longer an extra hypothesis of this route.
- The first edge loop builds the actual normalized deficit, the generic
  limit squeeze, the Richardson cancellation algebra, and the finite
  inverse-matrix identity.
- B1 connects the first two edges and proves `n^4*(zeta(3)-r_n) -> 1`
  and convergence of the unchanged actual rational roots.
- B2 constructs a rational corrected Richardson sequence with strictly
  positive error below `3/(5*n^5)`.
- B4 constructs `u_n=r_n+1/n^4`, proves
  `0<u_n-zeta(3)<6/n^5`, and proves that its reduced denominator divides
  `lcm(den(r_n),n^4)`.
- Only after B1 passed, B3 connected it to the accepted inverse-matrix
  edge and proved `K_n/n^4 -> 1`, with `K_n=1/(zeta(3)-r_n)`.
  B5 proved the dyadic block limit `n^4*(r_(2*n)-r_n) -> 15/16`.

The exact graph, prerequisite chronology, native targets, and receipts
are recorded in the [asymptotic spine](calibration/ZETA3_ASYMPTOTIC_SPINE.md)
and [machine-readable admission map](calibration/ZETA3_ASYMPTOTIC_ADMISSION_SPINE.json).

| Native scope | Exact checked source | Matching receipt |
|---|---|---|
| Four independent edges | `eb5d89e1f9e5a1e9c5839eae8377284dda61b26d` | [Edge passes](calibration/ZETA3_ASYMPTOTIC_EDGES_DUAL_NATIVE_PASS.json) |
| B1, B2, B4 | `29a745fa6e566500739f54168bb78cd4c0466b29` | [First bridge passes](calibration/ZETA3_ASYMPTOTIC_BRIDGES_DUAL_NATIVE_PASS.json) |
| B3, B5 | `45c96ad6c69c979a10499d48ab19f73d9d4e2f7a` | [Structural bridge passes](calibration/ZETA3_STRUCTURAL_ASYMPTOTIC_DUAL_NATIVE_PASS.json) |

All reported project declarations use only `propext`, `Classical.choice`,
and `Quot.sound`. No local Lean execution, research axiom, or existing
irrationality theorem supplies these constructions. These are native
intermediate work passes, separate from final certification, database
admission, production dual admission, or theorem-binary publication.

The earlier explicit root certificate and the order-five multiplier-720
exclusion also passed on both assigned workers; see the
[finite certificate record](calibration/ZETA3_EXPLICIT_CERTIFICATE_B_TIER.md).
The prepared order-seven extension was set aside in favor of the
all-order asymptotic work and has no claimed native acceptance here.

**The independent irrationality proof remains open.** The
`CofinalShiftedCertificate` receiver still needs an actual arithmetic
proof. The [global arithmetic assessment](calibration/ZETA3_GLOBAL_ARITHMETIC_GAP.md)
identifies precise reduced-gcd and residue alternatives and supplies a
rational countermodel to the general real asymptotic structure alone.
The [orthogonal-polynomial derivation](calibration/ZETA3_GLOBAL_ORTHOGONAL_ASYMPTOTIC_SPINE.md)
separately records the paper proofs of exterior rates, determinant
scales, coefficient growth, and unreduced-height obstructions.

## Zeta(7): Euler–Hankel positive approximation

The [statement and complete B-Tier proof](calibration/ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION.md)
identify the next structural theorem:
**ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION**.

For every pair of nonnegative integers J and m, the determinant of
[X - L_(J+i+j)] (indices 0 through m) is affine with strictly positive
rational slope. Its unique rational root rho_(J,m) satisfies

    0 < zeta(7) - rho_(J,m)
      <= 64 / (63 * 2^J * T_m(3)^2)
      <= (256/63) * 2^(-J) * (17+12*sqrt(2))^(-m).

The proof derives the exact positive remainder moment sequence, its
positive definite Hankel matrices, the constrained quadratic minimum,
and the identity with the positive resolvent approximants.

A separate finite integer test excludes rational denominators at most B.
Supplying that test for every B is the explicitly open
**ZETA7_EULER_HANKEL_DENOMINATOR_ADMISSION**. Its conditional irrationality
corollary is proved on paper; the arithmetic admission is not established.

The [theorem register and formalization graph](calibration/ZETA7_EULER_HANKEL_THEOREM.json)
record the exact objects and existing source interfaces. This is a
statement-first packet: the new Lean endpoint is not yet implemented or
submitted, and no new native or final certification is claimed.

## Zeta(7) Euler route

The phase-independent route has the fixed-depth equivalence:

```text
CofinalEulerCertificate
  <-> DiagonalEulerCertificate (J = k*k)
  <-> Irrational (oddZeta 3).
```

`OddZetaConditional/Zeta7EulerEnclosure.lean` supplies the classical
enclosure proof. `FactorialSeparation.lean` proves the generic factorial-tail
criterion. `Zeta7DiagonalEuler.lean` reduces each diagonal check to explicit
integer residue bounds, and `Zeta7DiagonalEquivalence.lean` assembles both
directions using the enclosure. The equivalence does not prove that the
cofinal arithmetic certificate holds.

The full target `+OddZetaConditional.Zeta7DiagonalEquivalence:leanArts`
finished on assigned `leaner-e-01` with native build exit 0 at source
`b77aa2b2fede16030a0bf6dd42697cd6c8905d67`. Both the enclosure and final equivalence modules were
actually built. [Exact native job](https://github.com/randogelist/test/actions/runs/47642107851/job/146058659862)
and [request-bound observation](calibration/ZETA7_DIAGONAL_NATIVE_WORK_PASS.json).
See [the exact statement, derivation, and evidence boundary](calibration/ZETA7_DIAGONAL_EULER_EQUIVALENCE.md).

## Explicit carry witnesses

The carry construction defines the rounded integer

```text
t_k = (2*k!*A_(k*k) + D_(k*k)) div (2*D_(k*k))
carry_k = t_(k+1) - (k+1)*t_k.
```

`Zeta7RoundedEuler.lean` proves that a failed diagonal check places the
actual factorial-scaled zeta value within `1/(k+2)` of this specific
rounded integer. `Zeta7CarryWitness.lean` uses the factorial recurrence to
prove that a nonzero carry forces success at k or k+1, and exports an
executable selector with its correctness theorem. A nonzero modular
residue is also sufficient. The cofinal carry condition remains an
explicit, unproved input to the irrationality receiver.

The extension includes finite certificates for `eulerCheck 4 16 = true`,
rounded values 24 and 121 at k=4 and k=5, and carry 1 at k=4.
`Zeta7PositiveEuler.lean` formalizes the positive harmonic recurrence
and its equality to the existing finite Euler sum. The full integration
target passed on `leaner-e-01` at source
`bf3cac4811d409d24602932ced722f83a1ec6bd5`, with native build exit 0.
[Exact native job](https://github.com/randogelist/test/actions/runs/47644752759/job/146067046466)
and [request-bound observation](calibration/ZETA7_CARRY_NATIVE_WORK_PASS.json).

Passed integration target: `+OddZetaConditional.Zeta7CarryWitness:leanArts`.
See [the witness construction and open arithmetic input](calibration/ZETA7_CARRY_WITNESS.md).

The [AHVRPNT and carry-residue analysis](calibration/ZETA7_AHVRPNT_CARRY_BRIDGE.md)
proves an exact prime congruence and denominator-growth bounds on paper,
and identifies a sufficient prime-indexed carry target. Its cofinal
nonvanishing theorem remains open. The congruence and exact window now
have a native-checked arithmetic target below; the denominator-growth
analysis remains a paper derivation.

## Exact residues and carry windows

The full `+OddZetaConditional.Zeta7CarryArithmetic:leanArts` target passed
on both `leaner-e-07` and `leaner-e-08` at source
`ea4fe039258c43e48b7b57c83ca1645e03571297`. Both workers actually built the final
carry-equivalence and integration modules, using compatible imports whose
source and prior build evidence are retained in the
[request-bound native observations](calibration/ZETA7_RESIDUE_NATIVE_WORK_CHECKS.json).
[Worker 07 job](https://github.com/randogelist/test/actions/runs/47649570791/job/146082336232)
· [Worker 08 job](https://github.com/randogelist/test/actions/runs/47649570791/job/146082336238).

The target proves the exact zero-carry window, the strict bound
`-(k+1) < carry_k < k+1` for `k >= 2`, and the pointwise equivalence
between nonzero carry and the next rounded integer modulo `k+1`.
It exports the full characterization
`CofinalRoundedResidueCertificate <-> Irrational (oddZeta 3)`.
The cofinal certificate itself remains unproved.

The direct prime-cut numerator congruence and factorial-binomial evaluator
are included. Exact finite values `t_7 = 5082` and `t_11 = 40250076`
give carry zero at six and a nonzero carry at ten, supplying a checker
witness at ten or eleven without a cofinal hypothesis.
See [the derivations, theorem map, and arithmetic frontier](calibration/ZETA7_RESIDUE_ARITHMETIC.md).
The new prime-square diagonal valuation in that note is explicitly a
paper proof, separate from the compiled endpoints.

The two ordinary native results do not instantiate production dual
admission: the current contract records that protocol as not connected.
No final certification, database admission, or theorem-binary publication
is asserted.

## Original conditional receiver

This independent source package does not change the root MMSM project goal.
It uses Lean 4.33.0 and the existing exact Mathlib foundation
`db584cd6d46c92f209a44c0f1c829460d327499d`, with the same locked transitive
dependencies as B-Tier-Lean-Tree-Mirror.

## Frozen endpoint

For each integer k >= 1, set x = Re(zeta(2k+1)), using Mathlib's
`riemannZeta`, not an abstract replacement. Under the compatible providers
listed below, x is irrational.

* Single weight: `AttackOnZeta.HVR_GP_AHVRPNT_ODD_ZETA_IRRATIONALITY`.
* All weights (requires a separate compatible input for each k >= 1):
  `AttackOnZeta.HVR_GP_AHVRPNT_ALL_ODD_ZETA_IRRATIONALITY`.
* Weight seven: `AttackOnZeta.HVR_GP_AHVRPNT_ZETA7_IRRATIONALITY`.

## Explicit provider register (not supplied by this receiver)

| Provider | Exact scope | Evidence |
| --- | --- | --- |
| `PhaseData k` | Actual rational Hankel determinant root, positive approximation error, nonprincipal prime-conductor rounding, factorial clearing of each rational denominator, eventual phase error <= p^(-1+epsilon) for every epsilon>0. | Admitted input |
| `CircleRealization P` | Exact regularized von Mangoldt additive-twist series on Re(s)>1 and analytic extension to the closed radius-1/4 disk centered at 1. Intended source: RH/GRH, characterwise AHVRPNT and QQRH. | Admitted input |
| `JensenInput P C` | Eventual near-principal phases imply an eventual positive log-energy lower bound at every strict rate below 2k log(2)/pi. | Admitted analytic estimate, not formally proved here |
| `HVRMixedPacket C` | Continuous packet cells, exact zeroth cell equal to the angular trace of the SAME regularized resolvent, and cofinal subexponential log-variation. | Open historical HVR identification and mixed growth provider |

The formal receiver does not pretend that historical GP/HVR/AHVRPNT/QQRH
theorems have already constructed these providers. The positive circle
energy is defined by the actual integral of the squared complex norm.
The historical characterwise Gram matrix construction is a proposed
realization; it is not separately formalized in this file, and it is not
needed in the final scalar contradiction.

## Paper-level quantitative spine

Set n_m=2^m and h_m=floor(sqrt(m))!. For weight 2k+1, the determinant
error is of order n_m^(-4k). Choose a prime p_m with
n_m^(4k)<p_m<2 n_m^(4k) for m>=1, and a nonzero additive residue
a_m by rounding down p_m h_m r_(n_m), subtracting one if necessary.
The required estimate is
|a_m/p_m-h_m x|<=p_m^(-1+epsilon) eventually for every epsilon>0.
Factorial clearing detects each possible rational x eventually.

For R_m(s), the additive prime-power resolvent regularized by
+1/((p_m-1)(s-1)), let Gamma be |s-1|=1/4 and define
E_m=(1/(2pi)) integral |R_m(1+exp(i theta)/4)|^2 dtheta.
For near-principal phases, consider the holomorphic defect
(s-1)(R_m(s)+zeta'(s)/zeta(s)), with central value -1.
The paper Jensen argument uses decay p_m^(-cos(theta)/4+o(1)) on
compact right semicircle subarcs. Jensen and the L2 bound on the
complement give the proposed lower rate
liminf log(1+E_m)/log(p_m) >= 1/pi. Therefore
liminf log(1+sqrt(E_m))/m >= 2k log(2)/pi.
This quantitative analytic step remains an explicit Lean input.

The mixed packet has V(m)=sum_{j=0}^m ||F(m,j)||_circle, where
F(m,0)=R_m on Gamma. Its cofinal subexponential growth means that for
every epsilon>0 and every M there exists m>=M with
log(1+V(m))<=epsilon*m.

## What the Lean receiver attempts to prove without new axioms

1. Rational x implies the eventual near-principal phase property
   by the two explicit phase providers (factorial clearing and rounding error).
2. The exact cell readout gives sqrt(E_m)<=V(m) by nonnegativity
   of all terms in the finite packet sum.
3. Choose c=(2k log(2)/pi)/2>0. The admitted Jensen estimate gives
   c*m<=log(1+sqrt(E_m)) eventually.
4. Choose m>=max(M,1) from the packet cofinal growth at epsilon=c/2.
   Log monotonicity gives c*m<=log(1+V(m))<c*m, contradiction.
5. Conclude irrationality of the actual zeta value; assemble all weights
   from the quantified provider family.

The module uses explicit theorem arguments rather than global research
axiom declarations or unfinished proof terms. No assertion is made that
the Lean kernel has accepted the source. The central open mathematical
obligation remains construction of the mixed HVR packet with the exact
cell readout and cofinal growth; the analytic and arithmetic providers
also need their own formal proofs.

## Native check binding (not submitted)

Repository: randogelist/attack-on-stokes
Branch: main
Package: attack-on-zeta
Lake target: OddZetaConditional
Source: OddZetaConditional.lean
Worker: UNASSIGNED

Native execution must be separately authorized for a specific E: Leaner
worker, using an immutable Test request for the exact published source
commit. No local Lean/Lake, CI polling or fallback is authorized.
A native work pass would check only this conditional source and is not
unconditional proof, final certification, database admission or binary
publication.
