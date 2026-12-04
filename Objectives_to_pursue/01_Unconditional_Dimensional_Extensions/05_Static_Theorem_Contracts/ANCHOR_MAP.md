# Anchor map · U00–U04

This map records existing source declarations that constrain the first static
contracts.  An anchor is not automatically a proof of the new target.

## U00 · Native context

| Existing source | Reused scope |
|---|---|
| `ModifiedNSE/Periodic.lean` | `Admissible`, `ClassicalOn`, `MaximalFront`, `Regular`, periodic pressure gauge |
| `ModifiedNSE/Euclidean.lean` | `Datum`, `Evolution`, `MaximalFront`, `Regular`, finite slices, energy and Sobolev-window fields |
| `ModifiedNSE.Periodic.regular_iff_lifetime_top` | periodic regularity/top-lifetime identification |
| `ModifiedNSE.Euclidean.regular_iff_top` | Euclidean regularity/top-lifetime identification |

## U01 · Fourier cores

| Existing source | Reused scope |
|---|---|
| `PriorityBase/PR01` | exact arithmetic Fourier reconstruction on the historical periodic `T³` scope |
| `Spine.Bridges.D2_TORUS` | periodic coordinate transform interface |
| `Spine.Bridges.D2_EUCLID` | Euclidean coordinate transform interface |
| `PriorityBaseDimensional.fourierCoordinates` | all-dimensional conjunction of the two transform interfaces |
| `ModifiedNSE.Physical.coeff` | periodic coefficient extraction used by Galerkin towers |
| `ModifiedNSE.Euclidean.angularFourier` | continuous-frequency transform of finite-energy slices |
| `ModifiedNSE.Euclidean.leray` | Euclidean transverse multiplier |

The existing coordinate interfaces do not yet by themselves provide the full
Fréchet inverse theorem or the Schwartz-to-`H∞` scope comparison requested by
U01.

## U02 · Gaussian laws

| Existing source | Reused scope |
|---|---|
| `B-Tier-Major-Major/GaussianCoordinates.lean` and related Measureman modules | abstract/periodic Gaussian coordinate infrastructure |
| `B-Tier-Mejor/MeasuremanGaussian.lean` | existing Gaussian event machinery at its registered scope |
| `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS` | prescribed-law interface to be instantiated |

The new target requires one fixed full-support law per dimension and domain.  It
must not be inferred merely from a parameter-dependent equivalent-law family.

## U03 · Maximal fronts

| Existing source | Reused scope |
|---|---|
| `PriorityBase.ClassicalFront.periodic_of_compatible_windows` | constructs a periodic maximal front from one common representative on compatible windows |
| `PriorityBase.ClassicalFront.euclidean_of_compatible_windows` | constructs a Euclidean maximal front from compatible windows plus a uniform kinetic bound |
| `PriorityBase.ClassicalFront.periodic_of_regular` | turns periodic global regularity into top-lifetime maximal-front evidence |
| `PriorityBase.ClassicalFront.euclidean_of_regular` | turns Euclidean global regularity into top-lifetime maximal-front evidence |
| `periodic_of_small_inverse_mass` | all-dimensional periodic global front for its displayed small class |
| `euclidean_of_small_inverse_mass` | all-dimensional Euclidean global front for its displayed small class and `d>1` |

These are important assembly anchors.  The missing U03 root is local existence
and compatible native windows for **every** smooth native datum, plus the
independent global `d=2` theorem.

## U04 · Cutoff references

| Existing source | Reused scope |
|---|---|
| `ModifiedNSE.PeriodicGalerkinTower` | periodic projected coefficient tower |
| `ModifiedNSE.Periodic.cutoffCharge` | lattice cutoff charge |
| `ModifiedNSE.Euclidean.FriedrichsFamily` | continuous-frequency projected family |
| `ModifiedNSE.Euclidean.cutoffCharge` | Euclidean spectral charge |
| `ModifiedNSE.Euclidean.rhs` | projected Euclidean Fourier equation |
| `PriorityBaseDimensional.energyTails` | abstract physical energy-path restart estimates, not existence of the cutoff families |

U04 must add global existence, energy bounds, physical reconstruction, exact
residuals and action regularity.  These are not supplied solely by the existing
structure declarations.

## Scope discipline

Historical compile receipts remain evidence only for their exact source and
theorem.  This anchor map performs no provider-pin adoption, Lean compilation,
axiom audit or evidence promotion.
