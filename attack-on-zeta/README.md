# Attack on Zeta — conditional odd-zeta irrationality

Status: the full zeta(7) carry and residue characterization has matching
native work passes on assigned workers 07 and 08 at source
`ea4fe039258c43e48b7b57c83ca1645e03571297`. Cofinal arithmetic success and
unconditional irrationality remain open. Native work checks are separate
from final certification and production dual admission.

## Montgomery and the odd-zeta identities

The [Montgomery and odd-zeta identity register](calibration/MONTGOMERY_ODD_ZETA_IDENTITIES_B-TIER.txt) connects the actual GP trace and sech moment to the two-shell Pearson pencil for ζ(7). Its rank calculation distinguishes that pencil from the canonical Euler–Hankel pencil below. The register also proves that reduced denominators rule out cofinal success for the finite Euler-seed width test. The [ζ(7) analytical dossier](../attack-on-zeta-odd/Zeta7Spine/ZETA7_ANALYTICAL_AX_WX_CX_BX_B_TIER.txt) tracks the remaining contour and valuation estimates.

## Uniform odd-zeta conjecture anchor

[CONJECTURE_ZETA_ODD](CONJECTURE_ZETA_ODD.md) fixes the all-odd adjacent
arithmetic-admission conjecture for the canonical Euler–Hankel roots.
The name is a transparent proposition, with no supplied axiom or proof.
It has an exact finite diagonal certificate characterization and an exact
specialization to the existing zeta(7) roots.

The [single import spine](OddZetaConditional/ConjectureZetaOddSpine.lean)
collects the canonical definitions, finite certificate checks, and
conditional irrationality and QQRH receivers. The
[uniform structural closure](calibration/CONJECTURE_ZETA_ODD_UNIFORM_CLOSURE.md)
derives the actual positive-error and half-contraction providers at every
odd weight. Its public all-odd irrationality implication takes only
`CONJECTURE_ZETA_ODD`. QQRH remains an additional condition in combined conclusions.

The conjecture-only uniform implication and the axiom-input theorem passed
on assigned native worker 1 at source `42a9af5999d3b5adf003f981a67a9e2f2487303c`.
The printed structural and implication dependencies are the three standard
logical axioms; the closed theorem additionally uses only `conjectureZetaOdd`.
See the [matching record](calibration/CONJECTURE_ZETA_ODD_UNIFORM_WORK01.json)
and [native job](https://github.com/randogelist/test/actions/runs/47695925083/job/146228828170).
The earlier `0e519f1` pass retained a structural-provider argument and has
its own historical record.

The separate [axiom-input work target](OddZetaConditional/ConjectureZetaOddAxiomInputWorkCheck.lean)
uses one explicit assumption of the frozen conjecture. Its matching native
work pass does not prove that conjecture. The base import spine remains axiom-free
with respect to this newly introduced conjecture input.

The [project endpoint map](calibration/CONJECTURE_ZETA_ODD_PROJECT_LINKS.md)
identifies the same conjecture as primitive Hankel-content escape and
exact GP score saturation. New prepared adapters connect the actual roots
to integer forms, Frontdoor quadratic witnesses, factorial separation,
and the seventh-zeta carry, window, and residue endpoints. The map also
records the QQRH conjunction and the open finite Riesz-to-content bridge.

## Conjecturized closure chain

The [conjecturized closure map](CONJECTURIZED_CLOSURE_CHAIN.md) now puts the
actual all-odd goal at the start of successive equivalences: factorial
separation, canonical admission, GP/spectral saturation, QQRH, native RH,
the selected Dirichlet/Dedekind chain, GrandRHPlus, PLSI, AHVRPNT exhaustion,
and the finite prime-Laguerre bound. Existing HXY, Cayley, HVR, L2/Hardy/Gram,
and local Satake packages supply additional branches.

The generic modules retain every new bridge as an explicit argument.
The opt-in [admitted assembly](OddZetaConditional/ConjecturalClosureAdmitted.lean)
declares eight named research assumptions and reuses the actual project
axiom objects. Its three all-odd closures use QQRH, historical scalar HVR,
or sharp AHVRPNT. No final odd-zeta goal or direct CZO inhabitant is declared
as an axiom in this new assembly. These are conjectural closures, not proofs
of the new bridge assumptions.

The new [native target](OddZetaConditional/ConjecturalClosureWorkCheck.lean)
checks the actual goal types and prints their distinct axiom dependencies.
Its evidence remains separate from the earlier uniform pass above.

## Zeta(3): asymptotic and anchored arithmetic spine

The actual reciprocal-cube determinant route has a constructed all-order
strict enclosure and a dependency-ordered spine. The original independent
irrationality target remains open. Its analytic enclosures and the
arithmetic certificate are distinct results.

The first four edges and five bridges passed the user-assigned native
workers 03 and 04. They prove the exact leading error asymptotic
`n^4*(zeta(3)-r_n) -> 1`, the inverse-moment scale `K_n/n^4 -> 1`,
the dyadic increment limit `n^4*(r_(2*n)-r_n) -> 15/16`, and positive
fifth-order corrected readouts. Their chronology and exact receipts are
preserved in the [first asymptotic spine](calibration/ZETA3_ASYMPTOTIC_SPINE.md)
and [first admission map](calibration/ZETA3_ASYMPTOTIC_ADMISSION_SPINE.json).

The next four independent edges were built first: the genuine polynomial
Euler operator, reciprocal-moment functionals, a shifted beta optimizer,
and a positive telescoping Cauchy-product comparison. Only after both
workers accepted all four edges were B6 and B7 constructed.

- **B6 — Euler–moment bridge:** for `E(p)=X*p'+p`,
  `L_(s+k)(E^k p)=L_s(p)` and `L_3(E^3 p)=p(1)`. The converse uniquely
  characterizes the reciprocal-cube functional. It also proves
  `L_3(E^3(X^j*p_n)-X^j*p_n)=1` for the actual canonical annihilator
  and every `j<n`.
- **B7 — refined actual enclosure:** for every `n>=1`,
  `1/((n+1)^2(n+2)^2) < zeta(3)-r_n < 1/(n(n+1)^2(n+2))`.
  Its exact width is `2/(n(n+1)^2(n+2)^2)`. The midpoint correction
  has absolute error below half that width; no nonzero claim is made
  for the midpoint error.
- **B8 — positive uncorrected Richardson:** after B7 passed, the existing
  `R_n=(16*r_(2*n)-r_n)/15` was connected to the refined endpoints.
  It satisfies `0<zeta(3)-R_n<4/(15*n^5)` for every `n>=1`.
  Its reduced denominator divides
  `15*lcm(den(r_n),den(r_(2*n)))`, avoiding the additional correction
  denominator in the earlier positive Richardson construction.

The exact new graph, prerequisite chronology, native targets, repair
record and theorem endpoints are recorded in the
[cube-structure spine](calibration/ZETA3_CUBE_STRUCTURE_SPINE.md) and its
[admission map](calibration/ZETA3_CUBE_STRUCTURE_ADMISSION_SPINE.json).
The tracked continuation contains ten named edges and nine named
bridges across the three maps, including the anchored continuation below.

| Native scope | Exact checked source | Matching receipt |
|---|---|---|
| E1--E4 | `eb5d89e1f9e5a1e9c5839eae8377284dda61b26d` | [First edge passes](calibration/ZETA3_ASYMPTOTIC_EDGES_DUAL_NATIVE_PASS.json) |
| B1, B2, B4 | `29a745fa6e566500739f54168bb78cd4c0466b29` | [First bridge passes](calibration/ZETA3_ASYMPTOTIC_BRIDGES_DUAL_NATIVE_PASS.json) |
| B3, B5 | `45c96ad6c69c979a10499d48ab19f73d9d4e2f7a` | [Structural bridge passes](calibration/ZETA3_STRUCTURAL_ASYMPTOTIC_DUAL_NATIVE_PASS.json) |
| E5--E8 | `46c70e63b5b64216d3df87755665e918dc6c3031` | [Cube-structure edge passes](calibration/ZETA3_CUBE_STRUCTURE_EDGES_DUAL_NATIVE_PASS.json) |
| B6, B7 | `27cc8a46ca221e8a2264b669e6b19f20bec719fc` | [Cube-structure bridge passes](calibration/ZETA3_CUBE_STRUCTURE_BRIDGES_DUAL_NATIVE_PASS.json) |
| B8 | `36de54fb83cbbd94f1c92353491af3eccffbdf5a` | [Refined Richardson passes](calibration/ZETA3_REFINED_RICHARDSON_DUAL_NATIVE_PASS.json) |
| E9, E10 | `1b2d4892b8adcbb8584821b12b0e814cf3aba819` | [Anchored arithmetic edge passes](calibration/ZETA3_ANCHORED_ARITHMETIC_EDGES_DUAL_NATIVE_PASS.json) |
| B9 | `f577722ab37e855c7fd120be244b2639c00508a4` | [Anchored arithmetic bridge passes](calibration/ZETA3_ANCHORED_ARITHMETIC_BRIDGE_DUAL_NATIVE_PASS.json) |

All reported declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. B6 was built with eleven reports per worker in the first
joint round; after a scoped B7 midpoint-normalization repair, the
successful joint round reused unchanged B6 and built B7 with seven
reports per worker. The receipts preserve both rounds. These are native
intermediate work passes, separate from final certification, database
admission, production dual admission or theorem-binary publication.

The [refined asymptotic consequences](calibration/ZETA3_REFINED_ASYMPTOTIC_CONSEQUENCES.md)
also give, on paper, a next-coefficient band [-6,-4] and exact adjacent
increment bounds of order n^(-5), with limiting lower/upper constants
2 and 6. Neither a next coefficient of -5 nor an adjacent-increment
limit of 4 follows from the enclosure alone.


### Anchored arithmetic continuation

The next two independent edges, E9 and E10, were checked before B9 was
constructed. E9 gives exact rational pole cancellation and local-integrality
closure; E10 gives actual dyadic Richardson error contraction by 71/100
and fixed-anchor bounds. With A=R_1, B=R_2 and D=B-A>0, B9 defines
T_n=(B*R_n-A*R_(2*n))/D and establishes

    1/(540*n^5) < zeta(3)-T_n < 600/n^5, n>=1,

together with T_1=0, the exact raw-order representation at n,2n,4n, and
its normalization/quartic/zero-seed coefficient identities. Its
local-integrality receiver explicitly retains both actual scaled-residual
hypotheses and the three fixed-anchor hypotheses.

The [anchored arithmetic spine](calibration/ZETA3_ANCHORED_ARITHMETIC_SPINE.md)
and [admission map](calibration/ZETA3_ANCHORED_ARITHMETIC_ADMISSION_SPINE.json)
record the prerequisite gate, exact native observations and scope.
The actual matrix-dilation theorem is a separate
[reviewed paper result](calibration/ZETA3_CUBE_DILATION_ANCHORED_FAMILY.md):
for fixed m outside explicit finite prime exceptions,
p_(m*p)(X)=p_m(X^p) modulo p^3 and p^3*r_(m*p)=r_m modulo p^3.
It proves p does not divide den(T_p), removing the entire selected p^3
factor from a fixed multiple of lcm(den(r_p),den(r_(2*p)),den(r_(4*p))).
It does not control the remaining reduced denominator.

The [fixed-filter theorem](calibration/ZETA3_FIXED_FILTER_DILATION_LIMIT.md)
proves that a fixed normalized finite combination can cancel the moving
prime pole in only finitely many fixed cofactor classes. For this actual
anchored family, T_k=0 exactly at k=1; each fixed k>=2 has
v_p(den(T_(k*p)))=3 for all but finitely many primes. Exceptions depend
on k, and this cubic lower bound does not exclude subquintic growth.

Two additional paper analyses identify limits of universal clearing:
the [exact Richardson denominator formula](calibration/ZETA3_RICHARDSON_DENOMINATOR_OBSTRUCTION.md)
and its divergent unreduced-clearing bound, and the
[Euler arithmetic normal form](calibration/ZETA3_EULER_ARITHMETIC_NORMAL_FORM.md),
whose minimal universal clearer is lcm(1,...,N)^3. These are structural
results, not a proof of the required reduced-height estimate.

For the anchored family, the exact open small-form condition is an
unbounded subsequence n_j with den(T_(n_j))/n_j^5 tending to zero.
The two-sided quintic bounds make this equivalent to shrinking its
denominator-cleared positive error. No such subsequence is established.


### Cross-inference: exponential anchored readout

The [cross-inference spine](calibration/ZETA3_CROSS_INFERENCE_SPINE.md)
and [register](calibration/ZETA3_CROSS_INFERENCE_SPINE.json) combine the
actual cube family with the compact Euler structure from the zeta(7) work.
At zero shift the Euler--Hankel root is exactly the existing reflected
readout, rho_(0,n)=rtilde_n. It is a different readout of the same
annihilator, with normalization outside the moment support.

The independently reviewed
[compact Euler derivation](calibration/ZETA3_EULER_COMPACT_CROSS_INFERENCE.md)
constructs the explicit family

    S_n=(99873*rtilde_n-98504*rtilde_(2*n))/1369,
    R=17+12*sqrt(2),
    R^(-n)/(294912*n^9) < zeta(3)-S_n < 390*R^(-n), n>=1.

Its error has exact exponential root rate 1/R. The anchor S_1=0 transfers
the actual cube dilation to p not dividing den(S_p), outside
p<=4 or p dividing 7*37*4105*12313. The full selected p^3 factor is removed
from 1369*lcm(den(rtilde_p),den(rtilde_(2*p))). The primitive unreduced
clearing still produces exponentially growing positive forms; no bound
on the fully reduced denominator is claimed.

A sufficient open target is an unbounded subsequence with den(S_n)/R^n
tending to zero. This is not asserted to be necessary at the boundary.
The finite inequality 390*B*den(S_n)<R^n would exclude every rational
denominator at most B; cofinal success remains unproved.

The [witness transport derivation](calibration/ZETA3_WITNESS_TRANSPORT_CROSS_INFERENCE.md)
proves that a fixed rational Möbius map preserves the reduced
denominator-times-error criterion up to fixed constants. It also gives
a distinct exact rational-interval exclusion route. The
[AHVR/HVR/Gram audit](calibration/ZETA3_AHVR_HVR_GP_ARITHMETIC_CROSS_INFERENCE.md)
constructs an actual finite von Mangoldt--Laguerre readout and identifies
its missing uniform amplification and integer-content control.
The synthesis also compares the subsequent framework AHVR-to-LCM
reassembly with its retained Beukers receiver.

All new results in this cross-inference batch are paper proofs or source
identifications. No new native submission, edge count, bridge count, or
closure signal is claimed. The existing E3/E4 continuation remains at
ten named edges and nine named bridges.


### A complete paired alternative on paper

The [paired-moment derivation](calibration/ZETA3_PAIRED_MOMENT_ARITHMETIC_ROUTE.md)
constructs the explicit integer family
`P_r = D^(3r)[x^(4r)*(x-1)^(3r)]/(3r)!` and forms
`B_r=A_r*zeta(3)-R_r`, with `lcm(1,...,4r)^3*R_r` integral.
A justified positive triple integral proves
`0<B_r<(3/2)*186624^(-r)` and the exact root rate `B_r^(1/r)->1/186624`.
The integer coefficient height has rate `A_r^(1/r)->186624`.
The PNT consequence `log(lcm(1,...,N))~N` gives the cleared-form rate
`e^12/186624<1`, completing the irrationality contradiction on paper.

This family is an exact specialization of the classical Beukers/Rhin–Viola
integrals. It changes the polynomial family and readout and is not a
structurally independent proof of the original determinant route. The
paper uses the stated standard analytic and PNT results; the full paired
argument has no claimed Lean/native acceptance here.

**The independent original-family proof remains open.** The cofinal
shifted certificate or a suitable reduced-denominator theorem still needs
an actual proof. The [global arithmetic assessment](calibration/ZETA3_GLOBAL_ARITHMETIC_GAP.md)
identifies that gap and gives a rational countermodel to the earlier
generic asymptotic structure alone. The
[orthogonal-polynomial derivation](calibration/ZETA3_GLOBAL_ORTHOGONAL_ASYMPTOTIC_SPINE.md)
records exterior rates, determinant scales, coefficient growth and
unreduced-height obstructions.

The earlier explicit root certificate and order-five multiplier-720
exclusion retain their separate
[finite certificate record](calibration/ZETA3_EXPLICIT_CERTIFICATE_B_TIER.md).
The prepared order-seven extension was set aside for all-order work and
has no claimed native acceptance here.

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
record the exact objects and existing source interfaces.

The [conditional Lean spine](calibration/ZETA7_EULER_HANKEL_CONDITIONAL_SPINE.md)
now has a native conditional work pass for the generic rational-separation receiver, the
actual Euler–Hankel data, the positive-error bound, finite checker soundness,
and the conditional irrationality composition. Its four explicit inputs are
the actual positive moment model, the determinant/variational bridge, the
Chebyshev trial bridge, and the cofinal reduced-denominator admission.

The core
[Zeta7EulerHankel.lean](OddZetaConditional/Zeta7EulerHankel.lean)
takes these as ordinary arguments. The separate
[Zeta7EulerHankelAxioms.lean](OddZetaConditional/Zeta7EulerHankelAxioms.lean)
declares four named research axioms and exports the optional conditional
closure. AX01 and AX02 now have constructed native-checked witnesses. AX03
remains the open Chebyshev formalization bridge; AX04 is the unproved
arithmetic claim. The original four-axiom wrapper retains its historical
interface; the current original-route receiver supplies AX01 and AX02.

The full target +OddZetaConditional.Zeta7EulerHankelWorkCheck:leanArts passed
on leaner-e-07 at source c08b6e118703d4e277dc288fb4943522ee69621e, with native build
exit 0. See the [request ledger](calibration/ZETA7_EULER_HANKEL_NATIVE_REQUESTS.json),
[matching native evidence](calibration/ZETA7_EULER_HANKEL_NATIVE_WORK_PASS.json),
and [native job](https://github.com/randogelist/test/actions/runs/47667713309/job/146139468429).
All four new modules were compiled. The parameterized theorem and generic
receiver report only propext, Classical.choice and Quot.sound; the optional
wrapper adds exactly AX01–AX04. That report describes the original source.
The subsequent constructions below remove AX01 and AX02 from the current
receiver's open inputs. These native work passes do not establish unconditional
irrationality or final certification.

## Zeta(7): strengthened identity edges and adjacent-root route

The [strengthening packet](calibration/ZETA7_EULER_IDENTITY_STRENGTHENING.md)
and [matching native record](calibration/ZETA7_EULER_IDENTITY_STRENGTHENING.json)
record a full E07 work pass at source 65f83f2b6275fc8a0b161105ca616c990ec054b1.

**AX01 is constructed:** the actual Euler remainder is an integrable positive
moment sequence, its finite Gram forms have the exact integral-square
readout, and every nonzero coefficient vector has strictly positive energy.
The constructed moment theorem reports only propext, Classical.choice and
Quot.sound.

The exact next increment d_J = L_(J+1)-L_J satisfies

    d_J < zeta(7)-L_J <= 2*d_J,

giving an adaptive rational enclosure from adjacent Euler sums. The
degree-zero Hankel root is proved to be exactly L_J. A general rational
remainder profile can now replace the coarse Euler envelope.

The moment support also contracts every quadratic form by one half under
J -> J+1. The constructed determinant/variational bridge now gives

    0 < zeta(7)-rho_(J+1,m) <= rho_(J+1,m)-rho_(J,m).

Thus the adjacent-root arithmetic test is

    B * den(rho_(J+1,m)) * (rho_(J+1,m)-rho_(J,m)) < 1.

The original route now has **two** open inputs: the Chebyshev bridge and
original denominator admission. The adjacent-root route has **one**:
its adjacent arithmetic admission.
The adjacent admission is a different sufficient condition, with no proved
cofinal witness family or asserted equivalence to the original admission.

The earlier three-input and two-input receivers passed the [identity-stage native check](https://github.com/randogelist/test/actions/runs/47670075681/job/146146960242).
Their printed dependencies contain only the standard axioms. That historical
work check exposed the determinant bridge as an input; the construction
below supplies it. The historical adjacent wrapper retains its two named
research axioms and its original dependency report.

## Zeta(7): constructed determinant minimum and one-input receiver

The [AX02 construction](calibration/ZETA7_EULER_VARIATIONAL_CONSTRUCTION.md) supplies the exact
determinant/variational bridge for the actual Euler--Hankel roots.
For H_(J,m)=[zeta(7)-L_(J+i+j)] and u=(1,...,1), it proves

    slope_(J,m) = det(H_(J,m)) * (u^T H_(J,m)^(-1) u) > 0,
    0 < zeta(7)-rho_(J,m)
      = 1/(u^T H_(J,m)^(-1) u)
      = min_(sum a_i=1) a^T H_(J,m) a.

The generic quadratic-minimum and rank-one determinant edges passed first;
the actual adapter then passed E07 at source e69c4083e092def1318ac7479bf0061af504f8cb.
The [native record](calibration/ZETA7_EULER_VARIATIONAL_CONSTRUCTION.json) and [native job](https://github.com/randogelist/test/actions/runs/47671936813/job/146152890729)
bind the exact source, immutable request and six printed dependency reports.

The adjacent enclosure and finite rational-denominator exclusion now have
no open structural inputs. The current theorem
`ZETA7_IRRATIONAL_OF_ADJACENT_ADMISSION` takes only `AdjacentAdmission`.
The optional arithmetic wrapper adds exactly one research axiom to the
standard axioms. The original Chebyshev receiver retains its separate
trial bridge and original denominator admission.

No cofinal arithmetic witness family has been proved. These native work
passes are separate from unconditional irrationality, final certification,
database admission and theorem-binary publication.

## Zeta(7): degree escape and finite carry transport

The [cross-inference packet](calibration/ZETA7_EULER_CROSS_INFERENCE.md)
adds complete B-Tier paper derivations to the constructed Euler--Hankel
spine. Its [analytic edge](calibration/ZETA7_EULER_DEGREE_ESCAPE_ANALYSIS.md)
and [arithmetic edge](calibration/ZETA7_EULER_DEGREE_ESCAPE_ARITHMETIC.md)
prove that every path J -> infinity, m=o(J) satisfies

    liminf log(den(rho_(J+1,m)) * (rho_(J+1,m)-rho_(J,m)))/J
      >= (4/3)*log(2) > 0.

Thus all sublinear-degree paths fail the adjacent arithmetic test eventually,
even for B=1. The original Chebyshev integer test has the same obstruction.
The proof combines a uniform positive-moment error bound with seventh-order
prime-pole survival outside the divisors of an explicit Jacobi numerator;
it uses elementary binomial prime estimates, without PNT or AHVRPNT.

A successful cofinal witness family must have unbounded degree. If its
Euler cutoff J tends to infinity, its degree must remain at least a positive
proportion of J. Bounded J with growing degree remains unexcluded.
No sufficiency of comparable degree is claimed.

The packet also gives exact positive Hankel-minor and primitive-gcd forms
of the arithmetic test, and a constructive transport: one adjacent
certificate at budget N! forces a nonzero rounded-Euler carry in an
explicitly bounded finite window.

These are paper results, recorded in the
[cross-inference register](calibration/ZETA7_EULER_CROSS_INFERENCE.json).
The prior native conditional closure and its one remaining AdjacentAdmission
input are unchanged. No new native pass or arithmetic admission is claimed.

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

## Weighted quadratic trial and cube-to-seventh cross

The new [strengthening packet](calibration/ZETA7_WEIGHTED_TRIAL_AND_CUBE_CROSS.md)
keeps the actual Euler--Hankel roots and derives a rational quadratic trial
with diagonal exponential base \(10322/121>85\), improving the previous
Chebyshev envelope's base \(34+24\sqrt2<68\). A lower contraction bound puts
the adjacent gap within a factor of 17 of the actual error on the relevant
diagonal pairs and supplies a carry margin from two roots.

The same packet derives a weighted differential adapter from the generic
cube-moment source, an exact five-term seventh-power moment recurrence,
and a local congruence modulo \(p^4\). It specializes the existing principal
prime-estimate-to-LCM bridge at power seven and identifies the improved,
still-open final gcd margin.

[Zeta7EulerCrossInference.lean](OddZetaConditional/Zeta7EulerCrossInference.lean)
and its [opt-in WorkCheck](OddZetaConditional/Zeta7EulerCrossInferenceWorkCheck.lean)
are prepared source for the coordinate trial, exact pointwise quadratic
identities, and seventh-power LCM adapters. The full repeated-polynomial
integral bound, lower contraction, and weighted moment recurrence are paper
results here. No new native work pass or cofinal arithmetic supply is claimed.

## Gross Arithmetic Breakthrough (GAB)

The [GAB B-Tier dossier](GROSS_ARITHMETIC_BREAKTHROUGH/README.md) develops
the quaternionic Gross–Brandt, FDSP2, PLUS/NEG KINGS, and SOLOBOLO
connections to odd-zeta irrationality. The current v35 priority route is
one cofinal seed, two derivative/gamma selectors, and a reduced adjacent
Wronskian. Its common-state synchrony and Wronskian provider remain open;
the dossier does not claim an odd-zeta irrationality theorem or Lean
verification.

## Gross Arithmetic Breakthrough (GAB)

The [GAB B-Tier dossier](GROSS_ARITHMETIC_BREAKTHROUGH/README.md) is at
v36. The new common GP/SOLOBOLO carrier places the shifted-Hurwitz moment
models and the GP endpoint in one Hilbert space with common commuting
multiplication operators. Derivative/gamma raw KINGS channels are two
readouts of one target/seed vector. The common integer dual-row adapter
and arithmetic reduced-Wronskian identification remain open.

## Gross Arithmetic Breakthrough (GAB)

The [GAB B-Tier dossier](GROSS_ARITHMETIC_BREAKTHROUGH/README.md) is at
v37. It now cross-infers the GP-Stokes coefficient-functional
independence theorem and an eventual nonzero GP coefficient Wronskian
into the common GP/SOLOBOLO carrier. The arithmetic row adapter,
target contraction, and identification with the SOLOBOLO reduced
Wronskian remain open.

## Gross Arithmetic Breakthrough (GAB)

The [GAB B-Tier dossier](GROSS_ARITHMETIC_BREAKTHROUGH/README.md) is at
v38. It now contains a GP-derived common Plucker row state with an
eventually nonzero reduced Wronskian. The monomial construction does
not contract to the odd-zeta target; a target-isolating polynomial
sequence and denominator/height control remain open.
