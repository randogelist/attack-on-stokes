# Odd Steklov–Neumann minimization on the disk

[Left to Solve problem](https://lefttosolve.com/p/disk-minimization-conjecture-odd-stecklov-neumann) · [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/cd4476e06abe2d40772036019a0513e6e0d4b63c/statements/disk-minimization-conjecture-odd-stecklov-neumann.lean)

This is the precompilation map for the B-Tier proof dated 26 December 2026.
The upstream identifier spells the name `stecklov`. [Statement](Spine/Statement.lean)
keeps the definitions and the type of the original endpoint. It records that
type as a proposition. [main](main.lean) names it `SteklovOdd.Target` and
gives a conditional assembly. No proof of the whole conjecture is claimed.

## Current entry points

The aggregate target is `+main:leanArts` in package `SteklovOdd`, on Leaner 1
with Lean 4.33.0 and the locked local `NativeMathlib433`. A named module in
the table can also be requested as `+Spine.Module:leanArts`. Compatible
artifacts stay on E. Each work result belongs to one source revision.

For $m=k+1$ and $q=2πF(α)/m$, start at
[`target_of_reflected_orthogonal`](main.lean). It gives the exact proposition
from four groups of hypotheses. For comparison alone, use
`comparison_of_reflected_trials`, which accepts general upper approximants
and determines the common value $π/q$ at equality.

| Input to the conditional argument | What remains to prove in Lean |
|---|---|
| Scalar function $F$ | Establish continuity on $[0,1]$, $F(0)=0$, negative second derivative in the interior, and interior derivatives with nonnegative slope. For the proposed function $1/σ₁(I_t^2)$ this includes the first-mode and folded-operator arguments. |
| [`ReflectedBound`](Spine/SectorPartition.lean) | For each polynomial construct a periodic angular energy density with the correct integral. Prove the local weighted estimate on each proper subarc with zero mean, including fractions 0 and 1. |
| [`OrthogonalTrial`](Spine/DiagonalTrials.lean) | For every positive tolerance construct a real tuple on the symmetric arcs, orthogonal for mass and energy, with positive diagonal masses and the required diagonal energy bounds. Identify the modes and prove the truncation limit. |
| Equality classification | Prove equality at $π/q$ implies a common rotation modulo the two stated null differences. This needs the geometric equality cases and their compatibility. |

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

The latest [native build](https://github.com/randogelist/test/actions/runs/51885168766/job/160413628912)
completed with exit code 0 on [7a158875](https://github.com/randogelist/attack-on-stokes/tree/7a15887556df810e6823e4ae9c38309803bb1bcb/SteklovOdd).
The [immutable request](https://github.com/randogelist/test/blob/44c4e697e874aeeda4a281d220d249427e90e91e/requests/steklov-reduction-e01-7a158875-r1.json)
selected `+main:leanArts` on `leaner-e-01`. The package contains 26 Lean files,
84 public theorems, two private lemmas and 27 signature checks. This includes
12 new modules and 45 new public theorems since the earlier combined target.
The final job rebuilt `Spine.DiagonalTrials`, `Spine` and `main` and reused
compatible dependencies. The final compiler log had no Lean warnings.

| Earlier work check | Native result |
|---|---|
| [Initial aggregate](https://github.com/randogelist/test/actions/runs/51883169203/job/160407152331) | Leaner 1, build exit 0. The unused finiteness hypothesis on `sectorCost` is removed in this revision. |
| [Trial tools](https://github.com/randogelist/test/actions/runs/51883626996/job/160408660525) | Leaner 1, build exit 0 at [2f19bf21](https://github.com/randogelist/attack-on-stokes/tree/2f19bf21bd6e49aaac60b5ff38052d1e6a30cb9f/SteklovOdd). |
| [Earlier combined target](https://github.com/randogelist/test/actions/runs/51883858135/job/160409411717) | Leaner 1, build exit 0 at [bacdd0e2](https://github.com/randogelist/attack-on-stokes/tree/bacdd0e2c2d807b0179b7b2ff2df6f3c3dffeafa/SteklovOdd). |
| [Periodic partition](https://github.com/randogelist/test/actions/runs/51884674931/job/160412028070) | Leaner 1, build exit 0 for `+Spine.SectorPartition:leanArts` at [93a20593](https://github.com/randogelist/attack-on-stokes/tree/93a2059389de4b58ef2ba71dd8d369676120e4fe/SteklovOdd). |
| [Comparison and pairwise tests](https://github.com/randogelist/test/actions/runs/51885006837/job/160413085475) | Leaner 1, build exit 0 for `+main:leanArts` at [b4589b71](https://github.com/randogelist/attack-on-stokes/tree/b4589b713d48fbee4db0639e0cb90f2537f8a730/SteklovOdd). This predates `target_of_reflected_orthogonal`. |

See [NOTICE-OMA](NOTICE-OMA) for statement provenance.
