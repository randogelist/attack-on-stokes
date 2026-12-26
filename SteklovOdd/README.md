# Odd Steklov–Neumann minimization on the disk

[Left to Solve problem](https://lefttosolve.com/p/disk-minimization-conjecture-odd-stecklov-neumann) · [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/cd4476e06abe2d40772036019a0513e6e0d4b63c/statements/disk-minimization-conjecture-odd-stecklov-neumann.lean)

This is the precompilation map for the B-Tier proof dated 26 December 2026.
The upstream identifier spells the name `stecklov`. [Statement](Spine/Statement.lean)
keeps the definitions and the type of the original endpoint. It records that
type as a proposition. [main](main.lean) names it `SteklovOdd.Target` and
gives a conditional assembly. No proof of the whole conjecture is claimed.

## Current entry points

The aggregate target is `+main:leanArts` for `SteklovOdd`, on Leaner 1 with
Lean 4.33.0 and the locked local `NativeMathlib433`. Each module also has
a named target `+Spine.Module:leanArts`. Compatible artifacts remain on E.

For $0<α<1$ let $C(α)$ denote [`oddCosInf`](Spine/ProfileInf.lean), the
infimum of $E(g)/B_{I_α^2}(g)$ over finite real sums of the odd cosines
$g(x)=∑_ℓ a_ℓ\cos((2ℓ+1)x)$ with positive boundary mass. The symbol
$I_α^m$ denotes [`symArcs α m`](Spine/Statement.lean).

### Unconditional upper estimate

[`steklovEig_upper_oddCosInf`](Spine/ModeTrial.lean) gives, for $k+1=2r$ and $r≥1$,

$$σ_k(I_α^{2r}) ≤ r C(α).$$

The proof constructs the full real tuple from $h(x)=g(rx)$. Its entries
are $1$, $h$, $h\cos(jx)$ and $h\sin(jx)$ for $1≤j<r$. The two shifted
entries each have half the mass and half the energy of $h$. All distinct
entries are orthogonal for both forms. The proof approximates the infimum
directly with finite sums and requires no minimizer.

### Conditional comparison and exact statement

[`oddCosRecip`](Spine/ProfileBounds.lean) is $F(α)=1/C(α)$ in the interior
with prescribed values $F(0)=0$ and $F(1)=1$. Full-circle orthogonality
gives $C(α)≥1$. The upper construction supplies the trial family internally.
The previous [general comparison](main.lean) remains available for other
candidate functions.

| Entry in [main](main.lean) | Hypotheses beyond the index and set conditions | Conclusion |
|---|---|---|
| `profile_comparison` | Strict concavity of $F$ and `ProfileReflection` | The symmetric competitor minimizes the eigenvalue. Equality fixes its value at $r C(α)$. |
| `profile_symmetric_value` | Same two inputs | $σ_k(I_α^{2r})=r C(α)$ by applying comparison to the symmetric set itself. |
| `profile_symmetric_scaling` | Same two inputs | $σ_k(I_α^{2r})=r σ_1(I_α^2)$ including the case $r=1$. |
| `target_of_oddCosProfile` | Both inputs and geometric rigidity at $r C(α)$ | The exact proposition including the two null differences. |

Three proof obligations remain on this route.

1. Prove strict concavity of the fixed finite-profile reciprocal. The [secant proof](Spine/SecantSupport.lean) then supplies a nonnegative supporting slope and a positive intercept without a derivative assumption.
2. Prove [`ReflectedBound`](Spine/SectorPartition.lean) for every admissible boundary set and finite trace. Construct the angular energy density and justify the reflected local estimate, including empty and full fractions.
3. Prove rigidity at the common value. The local equality cases must yield a single rotation, up to both stated null differences.

## Upper trial modules

| Computation | Modules |
|---|---|
| Arc periodicity, dilation and exact volume | [ArcRotation](Spine/ArcRotation.lean), [SymVolume](Spine/SymVolume.lean) |
| Finite shifted polynomials and evaluation | [ModeDefs](Spine/ModeDefs.lean), [ModeEval](Spine/ModeEval.lean) |
| Fourier cancellation and the mass matrix | [FourierCancel](Spine/FourierCancel.lean), [WeightedProducts](Spine/WeightedProducts.lean), [ModeMass](Spine/ModeMass.lean), [ConstantMode](Spine/ConstantMode.lean) |
| Frequency separation and the energy matrix | [ModeEnergy](Spine/ModeEnergy.lean) |
| Dimension, orthogonality and the min–max bound | [ModeGram](Spine/ModeGram.lean), [ModeTrial](Spine/ModeTrial.lean) |
| Two-arc infimum, full-circle normalization and support | [ProfileInf](Spine/ProfileInf.lean), [FullCosine](Spine/FullCosine.lean), [ProfileBounds](Spine/ProfileBounds.lean), [SecantSupport](Spine/SecantSupport.lean) |

## Precompilation map

| Route | Named targets | Result in source |
|---|---|---|
| BX01 · quotient | [TrialBounds](Spine/TrialBounds.lean), [TrialContinuity](Spine/TrialContinuity.lean) | The union of the supports controls every linear combination. Continuity on the coefficient sphere gives bounded trial values. |
| BX01 · nonempty family | [TrialExistence](Spine/TrialExistence.lean) | `TrialInjective.transfer` uses finitely many zeros of a nonzero analytic trace on a compact period. One upper trial at tolerance 1 works on the competitor as well. |
| BX02–BX05 · scalar estimates | [Inventory](Spine/Inventory.lean), [Resolvent](Spine/Resolvent.lean), [Concavity](Spine/Concavity.lean) | Signature checks, scalar gap and curvature implications, and a strict tangent with positive intercept. The operator estimates are hypotheses. |
| BX06 · density and cuts | [PeriodDensity](Spine/PeriodDensity.lean), [WeightedCuts](Spine/WeightedCuts.lean), [CutTools](Spine/CutTools.lean) | The half-open indicator is lifted periodically. Inverting its affine weighted primitive gives continuous strictly increasing cuts and the exact sector cost. |
| BX06 · common zero | [MovingCuts](Spine/MovingCuts.lean), [TraceMoments](Spine/TraceMoments.lean), [Determinant](Spine/Determinant.lean) | A step cycles the moment rows, including the wraparound row. Parity gives a single nonzero coefficient vector. Its row sums are the actual integrals of the combined trial. |
| BX06 · local to global | [SectorPartition](Spine/SectorPartition.lean), [ReflectedTrials](Spine/ReflectedTrials.lean), [Lower](Spine/Lower.lean) | Periodic sums recover both total mass and energy. The reflected estimate gives `SectorEstimate` for the moving moments. |
| BX07 · upper trials | [Modulation](Spine/Modulation.lean), [MassPair](Spine/MassPair.lean), [EnergyPair](Spine/EnergyPair.lean), [DiagonalTrials](Spine/DiagonalTrials.lean) | `symmetric_upper_trials` reduces the uniform Rayleigh bound and injectivity to pairwise tests on a real tuple. |
| BX08–BX09 · equality and target | [Sector](Spine/Sector.lean), [main](main.lean) | `sectorRigidity` is a finite equality lemma with strictly positive sector energies. The final rotation remains an explicit input. |

The additional simplicity assertion BX10 lies outside the requested statement.
The 27 signature checks in [Inventory](Spine/Inventory.lean) and
[TrialTools](Spine/TrialTools.lean) are lookup aids. A native work check
does not certify the conjecture.

## Native work records

The latest [native build](https://github.com/randogelist/test/actions/runs/51886563823/job/160418081488)
finished with exit code 0 and no Lean warnings at [4ca4aa27](https://github.com/randogelist/attack-on-stokes/tree/4ca4aa275678eabe35f481984a9333b5a16f8f5f/SteklovOdd).
The [immutable request](https://github.com/randogelist/test/blob/adc8e927625cb163222e50e6c664dba8ab7ed651/requests/steklov-cosine-e01-4ca4aa27-r1.json)
selected `+main:leanArts` on `leaner-e-01`. This revision contains 41 Lean
files, 160 public theorems, 24 private lemmas and 27 signature checks.
It adds 15 modules and 76 public theorems to the previous aggregate.
The final job rebuilt `Spine.SecantSupport`, `Spine.ProfileBounds`, `Spine`
and `main` and reused compatible dependencies.

| Earlier work check | Native result |
|---|---|
| [Earlier four-input reduction](https://github.com/randogelist/test/actions/runs/51885168766/job/160413628912) | Leaner 1, build exit 0 at [7a158875](https://github.com/randogelist/attack-on-stokes/tree/7a15887556df810e6823e4ae9c38309803bb1bcb/SteklovOdd). |
| [Initial aggregate](https://github.com/randogelist/test/actions/runs/51883169203/job/160407152331) | Leaner 1, build exit 0. The unused finiteness hypothesis on `sectorCost` is removed in this revision. |
| [Trial tools](https://github.com/randogelist/test/actions/runs/51883626996/job/160408660525) | Leaner 1, build exit 0 at [2f19bf21](https://github.com/randogelist/attack-on-stokes/tree/2f19bf21bd6e49aaac60b5ff38052d1e6a30cb9f/SteklovOdd). |
| [Earlier combined target](https://github.com/randogelist/test/actions/runs/51883858135/job/160409411717) | Leaner 1, build exit 0 at [bacdd0e2](https://github.com/randogelist/attack-on-stokes/tree/bacdd0e2c2d807b0179b7b2ff2df6f3c3dffeafa/SteklovOdd). |
| [Periodic partition](https://github.com/randogelist/test/actions/runs/51884674931/job/160412028070) | Leaner 1, build exit 0 for `+Spine.SectorPartition:leanArts` at [93a20593](https://github.com/randogelist/attack-on-stokes/tree/93a2059389de4b58ef2ba71dd8d369676120e4fe/SteklovOdd). |
| [Comparison and pairwise tests](https://github.com/randogelist/test/actions/runs/51885006837/job/160413085475) | Leaner 1, build exit 0 for `+main:leanArts` at [b4589b71](https://github.com/randogelist/attack-on-stokes/tree/b4589b713d48fbee4db0639e0cb90f2537f8a730/SteklovOdd). This predates `target_of_reflected_orthogonal`. |

See [NOTICE-OMA](NOTICE-OMA) for statement provenance.
