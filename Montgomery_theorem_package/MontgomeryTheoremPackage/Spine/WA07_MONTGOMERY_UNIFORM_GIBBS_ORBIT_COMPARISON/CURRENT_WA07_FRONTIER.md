# WA07 current frontier

Status: canonical current-state index for the ordinary Montgomery route.
Branch authority: current `main` source.
Evidence class: B-Tier / prepared source unless a separate native receipt is cited.

## 1. Public semantic endpoint

The preferred one-input ordinary WA07 endpoint is

  MontgomeryTheoremPackage.Spine.
    WA07_MONTGOMERY_CANONICAL_DIAGONAL.Holds

definitionally

  WA07CanonicalDiagonalLaw.

The exact prepared quantifier-level equivalence is

  WA07CanonicalDiagonalLaw
  <->
  CriticalHighShellCanonicalDiniRatioLaw
  AND
  CanonicalFaceCoreSparseHybridScalarLaw.

The fixed diagonal precision is

  delta_n = 1/(n+1).

This is an exact repackaging, not an additional mathematical assumption.

## 2. Actual-zeta capstone

Prepared source theorem:

  WA07_MONTGOMERY_CANONICAL_DIAGONAL.
    ACTUAL_MONTGOMERY_MAXIMAL_PNT.

Its intended form is

  literal Mathlib RH
  + registered theorem-port support
  + WA07CanonicalDiagonalLaw
  -> MONTGOMERY_MAXIMAL_PNT(actualPrimeCountingProfile).

No native pass for the current WA07 source is claimed by this document.

## 3. Upper semantic observable

Let J(Y) be the canonical first inactive fourth-wavelet shell and let

  c(Y,j)
    = [max(0,(1+h_j) E_pair(Y,j))]^(1/4),

where E_pair is the signed centered pair-sum energy.

Define

  U(Y)
    = sum_(j<J(Y)) c(Y,j) / upperDiniNormalization(Y).

The upper law is exactly

  U(Y) -> 0.

Source:

  HighShellCanonicalDiniRatio_uncompiled.lean
  HighShellExactDiniFunctional_uncompiled.lean.

This is the preferred non-circular upstream upper research leaf.

## 4. Upper exact/mixing decomposition

The centered pair energy splits exactly into

  ExactCollisionExcess + NonzeroFrequencyMixing.

Corresponding fourth-root Dini costs are prepared in

  HighShellExactMixingDini_uncompiled.lean.

Separate sufficient laws:

  CriticalHighShellExactCollisionDiniLaw;
  CriticalHighShellNonzeroMixingDiniLaw.

Their conjunction implies the exact pair-Dini law.

### 4A. Exact-collision donors

Strong structured donor:

  CanonicalCriticalZeroPairSumRigid

(qualitative Sidon/pair-sum rigidity). It makes exact-collision cost zero.

Weaker structured donor:

  CriticalHighShellCollisionMultiplicityPowerSaving.

If M_collision(Y,h) is the largest exact pair-sum fibre and

  M_collision(Y,h) << h^(1-delta),

then, using V_h << log^2(h)/h, the collision Dini cost is summable.

Finite source theorem:

  upperFourthExactPairCollisionEnergy_le_multiplicity_mul.

Source/doc:

  PairCollisionMultiplicity_uncompiled.lean
  PAIR_COLLISION_MULTIPLICITY_DONOR.md.

### 4B. Nonzero-mixing donors

Semantic donor:

  CriticalHighShellNonzeroMixingDiniLaw.

Sign-free structured alternative:

  CriticalHighShellNonzeroSchurPowerSaving.

It uses an explicit real Schur-row witness L(Y,h) for

  sum_(Q:Lambda_Q != Lambda_P)
    |Re K_Y(Lambda_P-Lambda_Q)|.

A fixed power saving

  L(Y,h) << h^(1-delta)

would make the mixing Dini cost summable after the classical square-mass
estimate.

Source/doc:

  PairMixingSchur_uncompiled.lean
  PAIR_MIXING_SCHUR_DONOR.md.

### 4C. Single sign-free pair-complexity donor

Combine

  C_pair = M_collision + L_Schur.

`CriticalHighShellPairComplexityPowerSaving` asks for

  C_pair(Y,h) << h^(1-delta)

with one explicit Schur witness per active shell.

Conditional finite algebra already reduces centered pair energy to

  C_pair * V_h^2.

Source/doc:

  PairComplexityPowerSaving_uncompiled.lean
  PAIR_COMPLEXITY_POWER_SAVING.md.

This is a sign-free structured upper route.  Under only the coarse
multiplicity-aware square mass it admits the clean threshold
C_pair << h/log^(8+eta) h.

Because literal RH is already fixed in the ordinary capstone, Montgomery's
proved RH pair-correlation second-multiplicity theorem sharpens the square
mass to

  V_h << log h/h.

With this theorem-port support the preferred clean sign-free threshold is now

  C_pair << h/log^(6+eta) h,

and the exact fixed-log borderline representative is

  C_pair << h/[log^6 h (log log h)^4].

This is still stronger than the semantic signed Dini law.

### 4D. RH pair-correlation square-mass sharpening

Montgomery's proved pair-correlation theorem under RH gives

  sum_(0<gamma<=T) m_gamma^2 << T log T.

The canonical grouped wavelet coefficient is now closed source-level as

  a_gamma = m_gamma b_h(gamma),

and the explicit bandlimited spline already gives

  |b_h(gamma)| <= 20/(1+h),  0<gamma<=2h.

Therefore

  V_h << log h/h.

Prepared source/support:

  RHPairCorrelationSquareMass_uncompiled.lean
  RH_PAIR_CORRELATION_SQUARE_MASS.md
  PairComplexityRHSquareMass_uncompiled.lean.

This is theorem-port support under the already-fixed RH hypothesis, not a new
WA07 research leaf.

## 5. Sharp face semantic observable

The canonical diagonal root uses

  CanonicalFaceCoreSparseHybridScalarLaw.

For each requested precision it may choose, cofinally in height after one
admissible critical-time slack, either:

  GM branch:
    sparse bounded-independent retained coordinates with the dimension-free
    Gonek--Montgomery weighted localization theorem;

or

  Chen branch:
    sparse retained coordinates permitting exact bounded relations when they
    are compatible with the quarter-phase target.

The branch may vary with the selected height.

Source family:

  FaceCoreSparseHybrid_uncompiled.lean
  FaceCoreMassCarryingIndependent_uncompiled.lean
  FaceCoreWeightedScalar_uncompiled.lean
  related FaceCore sparse/Chen modules.

## 6. Face / upper orthogonality correction

The sharp compatible face law does NOT remove exact upper pair collisions.

For an exact face-core relation k, quarter compatibility requires

  sum k_gamma divisible by four.

Every upper pair relation

  gamma_i + gamma_j - gamma_k - gamma_l = 0

has total coefficient sum zero and is therefore automatically compatible.

Prepared theorem:

  faceCoreQuarterCompatible_of_coordinateSum_zero.

Consequently exact-collision Dini remains genuine internal upper content
unless one deliberately assumes a stronger exact-relation-free donor.

Source/doc:

  FaceCoreCompatibleKronecker_uncompiled.lean
  FACE_UPPER_ORTHOGONALITY.md.

## 7. Stronger historical donors retained only as alternatives

These remain valid sufficient routes but are not the semantic minimum:

  full CanonicalEffectiveLI;
  full/logarithmic face Kronecker LI;
  moving-order CriticalHighShellOffDiagonalLaw;
  fixed positive-log connected-fourth laws;
  PrimeConnectedFourthLogSaving with a prescribed 5+delta reserve;
  full operator/Bessel near-isometry;
  pair-sum Sidon rigidity.

Do not promote them to current primitive roots.

## 8. Literature boundary

Checked current literature does not close the upper canonical Dini law.

Global zero additive energy controls total quadruple crowding but not the
uniform exact fibre or Schur-row quantities of the sign-free structured
routes.

Recent Gowers uniformity has strong interval-length reach but the published
discrepancy scale does not directly reach the WA07 fourth-cumulant fluctuation
scale after four-shift aggregation.

Gafni--Tao reaches the correct polynomial fourth-moment scale under RH but
uses unsigned/Schur majorization that discards the center phase; it does not
supply the required signed Dini cancellation.

Thus no literature theorem currently justifies promoting WA07 upper closure.

## 9. Current minimal research interpretation

The mathematically canonical one-input statement is

  WA07CanonicalDiagonalLaw.

Internally its two observables remain genuinely distinct at current strength:

  upper:
    canonical signed pair Dini ratio -> 0;

  face:
    sparse hybrid recurrence cost -> 0 cofinally.

Structured donor research can attack either observable separately without
changing the public ordinary capstone.

## 10. Evidence boundary

All recent modules in this frontier are source-prepared and uncompiled unless
a separate exact request-bound WSL-Leaner receipt is produced.

No assistant-local Lean/Lake/kernel execution was performed.
No final certification, database admission, theorem-binary publication, or
unconditional Montgomery claim is made.
