# Grand-RH, PLSI, Fourier, and native analytic identity atlas

**Branch:** `main`  
**Classification:** `STATIC_STRONG_IDENTITY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** source catalogue only. Historical native receipts remain
bound to their exact historical commits and targets; this addendum is not a new
work pass, final certification, database admission, or theorem-binary
publication.

This addendum records the strongest analytic and arithmetic identities in the
Grand-RH/Poisson–Lelong lane that are not fully expanded in the central
A-Tierable axiom register. Most of the declarations below are conditional
identity theorems with explicit provider structures. They reduce one frontier
to another; they do not prove that the frontier is inhabited for the actual
all-automorphic universe.

Primary sources:

- [`../langlands-assembly/PLSI_TOP_LEVEL.md`](../langlands-assembly/PLSI_TOP_LEVEL.md),
- [`../langlands-assembly/PLSI_AXIOMATIC_MASTER.md`](../langlands-assembly/PLSI_AXIOMATIC_MASTER.md),
- [`../langlands-assembly/GRAND_RH_ARITHMETIC_SKELETON.md`](../langlands-assembly/GRAND_RH_ARITHMETIC_SKELETON.md),
- [`../langlands-assembly/GRAND_RH_NATIVE_CIRCLE_L2.md`](../langlands-assembly/GRAND_RH_NATIVE_CIRCLE_L2.md),
- [`../langlands-assembly/GRAND_RH_NATIVE_DENSITY.md`](../langlands-assembly/GRAND_RH_NATIVE_DENSITY.md),
- [`../langlands-assembly/GRAND_RH_NATIVE_AAUR.md`](../langlands-assembly/GRAND_RH_NATIVE_AAUR.md),
- [`../langlands-assembly/GRAND_RH_EULER_TAYLOR_EXCHANGE.md`](../langlands-assembly/GRAND_RH_EULER_TAYLOR_EXCHANGE.md),
- [`../langlands-assembly/GRAND_RH_LAGUERRE_BINOMIAL_ENVELOPE.md`](../langlands-assembly/GRAND_RH_LAGUERRE_BINOMIAL_ENVELOPE.md),
- `LanglandsAssembly.GrandRHArithmeticSkeletonAudit`.

---

# 1. Poisson–Lelong spectral identity

The frozen distributional identity is

```text
(∂_b + sqrt(-Δ_t)) ν = (2π)^(-1) Δ log|F|.
```

The source keeps the following inputs explicit:

```text
weak distributional test jets
integrability
Poisson evolution
Poincare–Lelong formula
zero multiplicity
functional-equation reflection
source separation.
```

The fundamental conditional equivalence is represented by

```lean
PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE.
```

Its correct reading is:

```text
exact PLSI analytic providers
--------------------------------
spectral conservation ↔ all registered zeros lie on the critical line.
```

PLSI by itself is not a zero-source theorem. The analytic providers are
load-bearing and cannot be replaced by the formal differential identity alone.

---

# 2. Global and local PLSI identities

## 2.1 Global family

Named root:

```lean
LanglandsAssembly.PoissonLelongTopLevel.PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
```

Identity:

```text
global PLSI spectral conservation
  ↔ GRAND_RH_PLUS for the same registered Langlands family.
```

The family and its zero data must be the same on both sides. An arbitrary or
empty abstract family is not all automorphic L-functions.

## 2.2 Local finite-place family

The local Euler factor is modeled by

```text
∏_j (1 - α_j exp(-log(q) z)),
```

with positive rank, `q > 1`, and nonzero Satake parameters. Finite complex
arithmetic supplies the factor-zero/parameter-zero correspondence and the
modulus-one criterion.

Named identity:

```lean
PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL.
```

Scope:

```text
local PLSI conservation
  ↔ unit-modulus Satake parameters
  ↔ unramified finite-place Ramanujan for the registered local family.
```

This does not assert ramified or archimedean temperedness.

## 2.3 Joint global/local identity

Named root:

```lean
GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN.
```

Identity:

```text
global PLSI conservation AND local PLSI conservation
  ↔ GRAND_RH_PLUS AND RAMANUJAN_GL.
```

The conjunction is exact under the supplied global and local adapters. Neither
component is manufactured by the conjunction theorem.

## 2.4 Top-level receiving theorem

```lean
LanglandsAssembly.PoissonLelongTopLevel.PLSI_TOP_LEVEL_CONDITIONAL_FORMAL_CLOSURE
```

consumes:

```text
forward Dedekind -> Grand -> Universal conditions
selected Dedekind RH premise
exact global and universal PLSI adapters
finite Satake-family data
exact local PLSI adapters
LocalZeroDomination.
```

It concludes the corresponding Universal-RH-plus, Grand-RH-plus, unramified
Ramanujan, and conservation statements. `LocalZeroDomination` is open and is
not a known automatic Langlands transfer.

---

# 3. PLSI / Cayley / QQRH atlas

Named root:

```lean
LanglandsAssembly.PLSIAxiomatic.PLSI_GLOBAL_CAYLEY_QQRH_EQUIVALENCE_ATLAS
```

The atlas connects one selected global family through:

```text
global PLSI conservation
  ↔ family Cayley zero loss
  ↔ family Cayley saturation
  ↔ family Cayley unit-energy preservation
  ↔ family all-slope QQRH
  ↔ family cofinal-slope QQRH
  ↔ GRAND_RH_PLUS.
```

The pointwise Cayley geometry comes from the structural identity package. The
family-level zero divisor, adapter, and exact normalization remain explicit.

---

# 4. AHVRPNT resolvent exhaustion

The PLSI lane distinguishes critical trace reconstruction from full-resolvent
exhaustion.

## 4.1 Defect identity

Named root:

```lean
AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE.
```

The full resolvent is represented as the critical-line trace plus a positive
off-axis kernel. Positivity gives:

```text
resolvent defect = 0
  ↔ every registered zero is on the critical line.
```

Exact anchor, integrability, and Hadamard decomposition are explicit provider
fields.

## 4.2 Arithmetic exhaustion identity

Named root:

```lean
AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI.
```

Required objects:

```text
AHVRPNTFamilyExtension
WeightedArithmeticReadout
ResolventDecomposition
AHVRPNTUniversalResolventExhaustion.
```

The weighted readout has two ordered limits:

```text
prime cutoff limit for each compact test
then compact-cutoff limit to the noncompact resolvent weight.
```

Fixed-test sharp reconstruction alone does not supply the second limit or the
family extension.

---

# 5. HVR–Satake–Ramanujan identity

The registered HVR probability measure on `[0,1]` gives normalized moments
`h_k` satisfying

```text
0 <= h_k <= 1.
```

The quantitative cofinal transport asks that for each admissible global zero
displacement bound `delta`, each local packet admits `C >= 0` and cofinally many
`k` with

```text
(1/n) Σ_j |α_j|^(2k)
  <= (1 + C h_k) exp(2 k log(q) delta).
```

Named roots include:

```lean
HVR_NORMALIZED_MOMENT_UNIT_INTERVAL
HVR_SATAKE_QUANTITATIVE_DISPLACEMENT
GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT.
```

At `delta = 0`, central-character unit product and cofinal power control force
each radius to equal one. HVR itself does not construct the transport or actual
Satake data.

---

# 6. PLSI axiomatic master equivalence

The source records the conditional skeleton

```text
finite prime-Laguerre bound
  ↔ GRAND_RH for the standard-L arithmetic model
  ↔ GRAND_RH_PLUS through two-sided ArithmeticPLSIAlignment
  ↔ global PLSI conservation
  ↔ Cayley/QQRH zero-loss atlas.
```

Named roots:

```lean
PLSI_IFF_FINITE_PRIME_LAGUERRE_BOUND
PLSI_HVR_LANGLANDS_RAMANUJAN_MASTER_EQUIVALENCE
REGISTERED_PLSI_HVR_MASTER_EQUIVALENCE
REGISTERED_PLSI_AXIOMATIC_MASTER_CLOSURE.
```

The joint selected identity is summarized by

```text
DEDEKIND_RH
  ↔ UNIVERSAL_RH_PLUS
  ↔ GRAND_RH_PLUS
  ↔ global PLSI conservation
  ↔ global+local PLSI conservation
  ↔ GRAND_RH_PLUS AND RAMANUJAN_GL.
```

This chain requires exact family alignment. Independently selected Dedekind,
Langlands, universal, PLSI, and Satake families cannot be equated by name.

---

# 7. Grand-RH prime-Laguerre arithmetic skeleton

For each automorphic datum, the Cayley coordinate is

```text
s(w) = 3 + 5 w/(1-w).
```

The finite arithmetic statistic is

```text
T_{π,k} = r_{π,k}
  - 5 Σ_{2 <= n <= floor(exp(4k))}
      Λ_π(n) n^(-3) L_k^(1)(5 log n).
```

The principal conditional spine is

```text
exact Taylor coefficients
+ exponential prime-Laguerre truncation tail
+ finite arithmetic subexponential bound
+ local Taylor obstruction
+ reflection
------------------------------------------
GRAND_RH.
```

Named roots:

```lean
GrandRHArithmeticSkeleton.GRAND_RH_CONDITIONAL_FORMAL_CLOSURE
GrandRHArithmeticSkeleton.GRAND_RH_iff_finiteArithmeticBound
GrandRHArithmeticSkeleton.GRAND_RH_ARITHMETIC_ATLAS
GrandRHArithmeticSkeleton.GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL.
```

The last theorem additionally requires `ExactAutomorphicCoverage` of the actual
all-number-field, all-rank unitary cuspidal universe. A smaller selected family
does not satisfy the intended target merely because it inhabits the abstract
interface.

---

# 8. Fourier and moment frontier

For a coefficient sequence `c_k` and every `b > 1`, write

```text
a_k = c_k / b^k.
```

The native source records the exact chain

```text
WeightedL2
  ↔ WeightedL1
  ↔ Subexponential
  ↔ PositiveToeplitz.
```

Named theorems include:

```lean
GrandRHNativeCircle.weightedL2_iff_weightedL1
GrandRHFourierClosure.weightedL1_iff_subexponential
GrandRHFourierClosure.positiveToeplitz_iff_weightedL1
GrandRHNativeCircle.positiveToeplitz_iff_weightedL2.
```

The implications are elementary/functional-analytic once the sequence is
fixed. The actual all-automorphic `AutomorphicWeightedL2` or equivalent
arithmetic estimate remains the RH-level frontier.

The completed-zero receiving theorem is

```lean
GrandRHNativeCircle.GRAND_RH_COMPLETED_FROM_WEIGHTED_L2.
```

It still consumes exact completed coverage, exponential tail, and Taylor
obstruction.

---

# 9. Native circle-density identity

The normalized circle Fourier base is constructed from Haar probability on
`AddCircle(1)`. It is not introduced as a Herglotz existence axiom.

For an absolutely summable sequence, the source defines a positive density
whose Fourier moments recover the coefficients. The native source proves the
exchange and obtains

```lean
GrandRHNativeDensity.circleMoments_iff_weightedL2_native.
```

Thus:

```text
CircleMoments c ↔ WeightedL2 c.
```

Named completed root:

```lean
GrandRHNativeDensity.GRAND_RH_COMPLETED_FROM_CIRCLE_MOMENTS.
```

This removes the abstract `DensityFourierExchange` interface for the native
circle route at source level. It does not supply actual universal automorphic
circle moments.

---

# 10. Native arithmetic unitary resolvent identity

`AAUR c` asks for a Hilbert-space unitary-orbit representation of the weighted
arithmetic moments for every `b > 1`.

The source constructs:

```text
L2(circle measure)
unit-modulus multiplication operator
surjective linear isometry
constant cyclic vector
moment readout <1,U^k 1>.
```

Named identity:

```lean
GrandRHNativeAAUR.aaur_iff_weightedL2.
```

Therefore:

```text
AAUR c ↔ WeightedL2 c
       ↔ WeightedL1 c
       ↔ Subexponential c
       ↔ PositiveToeplitz c.
```

The scalar resolvent identity is represented by

```text
Σ_{k>=0} w^k ∫ z^k dμ(z)
  = <1,(I-wU)^(-1)1>,     ||w|| < 1.
```

Named roots include:

```lean
GrandRHNativeAAUR.aaurResolvent_hasSum
GrandRHNativeAAUR.aaurScalarResolvent_hasSum
GrandRHNativeAAUR.completedRH_iff_automorphicAAUR
GrandRHNativeAAUR.GRAND_RH_COMPLETED_FROM_AAUR.
```

No native source theorem of holomorphic dependence or universal automorphic
AAUR is inferred solely from the geometric-series resolvent.

---

# 11. Completed Grand-RH equivalences

Under the exact continuation and coverage packages, the source exposes:

```lean
GrandRHCompletedEquivalence.GRAND_RH_COMPLETED_ON_IFF_WEIGHTED_L2
GrandRHCompletedEquivalence.GRAND_RH_COMPLETED_ON_IFF_AAUR.
```

The equivalence package requires explicit forms of:

```text
PrimeCayleyContinuationInputs
ContinuationDiskExactness
CompletedRightExactness
ExactCompletedCoverage
ExhaustiveCompletedCoverage.
```

Forward-only receiving theorems require fewer reverse hypotheses. The reverse
equivalence must not be used when only the forward Taylor obstruction is
available.

The Taylor-level identity is represented by

```lean
GrandRHTaylorEquivalence.logarithmicTaylor_subexponential_iff_zeroFree
GrandRHTaylorEquivalence.GRAND_RH_iff_finiteArithmeticBound_of_continuation.
```

This separates analytic zero-free continuation from the arithmetic coefficient
bound.

---

# 12. Prime-Laguerre finite envelope

The source derives, for `x >= 0`,

```text
|L_k^(1)(x)|
  <= (5/4) 5^k exp(x/4).
```

Outside the cutoff `n > exp(4k)`, this yields an exponentially decaying tail
with ratio bounded by `677/1000` after the registered numerical estimate.

Named roots include:

```lean
GrandRHLaguerreEnvelope.laguerreOne_abs_le_exp
GrandRHLaguerreEnvelope.laguerreTailEnvelope_native
GrandRHLaguerreEnvelope.exponentialTail_of_primeIdentity_and_absoluteMoment.
```

This is a scalar/finite-binomial theorem. It does not prove the universal
prime-Laguerre cancellation bound.

---

# 13. Euler/Taylor exchange and scalar Laguerre generating formula

The exact scalar formula is

```text
Σ_{k>=0} L_k^(1)(x) w^k
  = exp(-x w/(1-w)) / (1-w)^2,
  x >= 0, |w| < 1/5.
```

Absolute double-sum control permits exchange of the Taylor and prime sums. The
Cayley derivative normalization is

```text
s'(w) = 5/(1-w)^2.
```

The source route turns the actual Euler logarithmic-derivative germ into the
`PrimeLaguerreIdentity` interface, provided:

```text
actual EulerCayleyGerm
absolute prime moment
scalar Laguerre expansion
pole-aware continuation
pole-factor analyticity at the center.
```

The scalar generating formula was initially left as an explicit input and then
prepared in the subsequent `GrandRHLaguerreGenerating` source. Its native
status must be read from a matching source-bound audit, not inferred from this
register.

---

# 14. Exact HVR normalization obstruction

The historical `HVRPositiveResolvent` is a probability measure on `[0,1]`, so
its zeroth moment equals one. The raw finite prime-Laguerre statistic has a
normalization-dependent zeroth term:

```text
pole-free Q=1 case: T_{π,0}=0
canonical zeta pole factor Q(s)=s-1: T_{π,0}=5/2.
```

The source records the obstruction as

```lean
GrandRHCayleyGeometry.no_raw_normalized_moment_lift_at_constantPoleFactor.
```

Therefore raw equality

```text
T_{π,k} = registered probability-normalized HVR moment k
```

cannot serve as a universal automorphic lift under these normalizations. In
addition, `T_{π,k}` may be complex. The viable routes are complex circle
moments/AAUR or a separately normalized weighted HVR domination theorem.

This negative result is important: it rules out an apparently short but
incorrect bridge from the historical HVR endpoint to the universal arithmetic
coefficients.

---

# 15. Open provider matrix

| Identity family | Structural theorem currently available | Principal missing provider |
|---|---|---|
| PLSI critical-line | conservation iff zero line | actual analytic providers for each desired completed-L datum |
| Global PLSI | conservation iff Grand RH-plus | exact all-family adapter and coverage |
| Local PLSI | conservation iff Ramanujan | actual local Satake family, local analytic adapter, all desired places |
| HVR–Satake | quantitative cofinal implication | cofinal transport and central-character unitarity for actual data |
| AHVRPNT exhaustion | exhaustion iff global PLSI | family extension, ordered noncompact limit, resolvent decomposition |
| Prime-Laguerre | finite bound iff Grand RH | universal arithmetic subexponential/weighted-L2 estimate |
| Circle moments | circle moments iff WeightedL2 | automorphic circle moments for every covered datum |
| AAUR | AAUR iff WeightedL2 | universal automorphic unitary-resolvent realization or equivalent bound |
| Completed equivalence | completed RH iff WeightedL2/AAUR | continuation exactness, reverse-zero exactness, exhaustive coverage |
| Universal target | selected bridge equivalences | genuine all-automorphic universe and exact cross-family transport |

---

# 16. Evidence boundary

Historical receipts report successful native work checks for exact earlier
revisions of the Grand-RH arithmetic audit. Those receipts establish only the
named declarations at those exact sources. Later source additions, this
addendum, and current `main` require their own exact request-bound evidence.

The logical distinction is:

```text
identity theorem with explicit providers
  != construction of the providers
  != all-automorphic coverage
  != unconditional Grand RH or Ramanujan
  != final certification or publication.
```

No new axiom, provider, worker assignment, compile request, or evidence
promotion is introduced by this atlas.
