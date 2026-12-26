# Odd Steklov–Neumann minimization on the disk

[Left to Solve problem](https://lefttosolve.com/p/disk-minimization-conjecture-odd-stecklov-neumann) · [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/cd4476e06abe2d40772036019a0513e6e0d4b63c/statements/disk-minimization-conjecture-odd-stecklov-neumann.lean)

This is the precompilation map for the B-Tier proof dated 26 December 2026.
The upstream identifier spells the name `stecklov`. [Statement](Spine/Statement.lean)
keeps the definitions and the type of the original endpoint. It records that
type as a proposition. [main](main.lean) names it `SteklovOdd.Target` and
gives a conditional assembly. No proof of the whole conjecture is claimed.

## Native build

| Item | Selection |
|---|---|
| Package and target | `SteklovOdd` and `+main:leanArts` |
| Worker | `leaner-e-01` only |
| Foundation | Lean 4.33.0 and the source revision's locked `NativeMathlib433` |
| Coverage | 12 modules under [Spine](Spine), [aggregate](Spine.lean) and [main](main.lean) |
| Scope | 39 public theorems, one private lemma and 27 signature checks, prepared for a native work check |

The aggregate requests the selected import trees once. It leaves compatible
outputs on E. Individual rows can be isolated with the corresponding
`+Spine.Module:leanArts` target. Cache availability and native success
require a matching worker record.

## Independent trial-space target

The first job requests `+main:leanArts` at
[17b175f6](https://github.com/randogelist/attack-on-stokes/tree/17b175f671202c4c4f07d660dedca3a753a6343b/SteklovOdd)
with 26 theorems and 18 checks. The second job targets `+Spine.TrialTools:leanArts`
and depends only on [Statement](Spine/Statement.lean), [MinMax](Spine/MinMax.lean),
[TrialBounds](Spine/TrialBounds.lean) and [TrialTools](Spine/TrialTools.lean)
plus their Mathlib dependencies. A final aggregate requests both branches together through
`+main:leanArts`. Each worker result applies only to its own revision and target.

| Completed prerequisite work check | Native result |
|---|---|
| [Initial aggregate](https://github.com/randogelist/test/actions/runs/51883169203/job/160407152331) | Leaner 1, build exit 0. The unused finiteness hypothesis on `sectorCost` is removed in this revision. |
| [Trial tools](https://github.com/randogelist/test/actions/runs/51883626996/job/160408660525) | Leaner 1, build exit 0 at [2f19bf21](https://github.com/randogelist/attack-on-stokes/tree/2f19bf21bd6e49aaac60b5ff38052d1e6a30cb9f/SteklovOdd). |

The combined entry point `comparison_of_moving_trials` gives the desired
comparison and shows that equality forces the common value π/q. It needs tuple
existence, continuity on the coefficient sphere, the sector construction with
its local estimates, and the approximating symmetric trials. Geometric rigidity
is still needed to conclude that equality implies a rotation.

[TrialBounds](Spine/TrialBounds.lean) proves the scale laws for evaluation,
mass and energy. These give `trialQuot_scale` and reduce boundedness from
above to continuity on the unit sphere via `trialValues_bdd_of_continuous`.
Nonnegativity alone gives `trialMaxima_bddBelow` and `steklovEig_nonneg`.
The upper-bound entry point `steklovEig_upper_of_trials` takes just the
approximating tuples. Nonnegativity by itself cannot show boundedness from above.
[TrialTools](Spine/TrialTools.lean) adds nine checks for analytic continuation,
change of variables, differentiation under the integral and extremal bounds.

## Proof dependencies

Write $m=k+1=2r$, $F(t)=1/\sigma_1(I_t^2)$ and $q=2\pi F(\alpha)/m$.
The common comparison value is $\pi/q=r/F(\alpha)$.

| Endpoint | Reusable Lean entry points | Further formal work |
|---|---|---|
| BX01 · min–max | [MinMax](Spine/MinMax.lean) · `steklovEig_lower`, `steklovEig_upper` | Give an admissible tuple, quotient continuity on the unit sphere and approximating upper tuples. Identify the harmonic spectral space for equality. |
| BX02 · first mode | [Inventory](Spine/Inventory.lean) · Poisson representation, self-adjoint extrema | Formalize the first-index inequality, rigidity and odd first trace, including the endpoint fractions. |
| BX03 · folded operator | [Inventory](Spine/Inventory.lean) · compact spectral theorem, Rayleigh norm, log-sine integrals | Identify the folded kernel and prove compactness, symmetry, positivity and a simple leading mode. |
| BX04 · bounds | [Resolvent](Spine/Resolvent.lean) · `resolvent_gap_small`, `resolvent_gap_large`, `resolvent_row_small`, `resolvent_row_large` | Supply the operator and integral estimates used in the two regimes. |
| BX05 · curvature | [Resolvent](Spine/Resolvent.lean) · coefficient, Cauchy, endpoint and second derivative sign. [Concavity](Spine/Concavity.lean) · `reciprocal_support_data` | Differentiate the eigenpair and derive the endpoint equation, continuity and curvature after scaling. |
| BX06 · sector lower bound | [Moments](Spine/Moments.lean) → [Determinant](Spine/Determinant.lean) → [Sector](Spine/Sector.lean) → [Lower](Spine/Lower.lean) · `lower_of_moving_sectors` | Build equal-weight cuts, prove periodic row rotation, and realize `SectorEstimate` by reflection and conformal change of variables. |
| BX07 · upper bound | [Modulation](Spine/Modulation.lean) · `fourierCoeff_modulate`, `paired_shift`, `paired_shift_sum` | Prove rotation orthogonality, independence and weighted energy convergence for the real trial family. |
| BX08 · rigidity | [Sector](Spine/Sector.lean) · `sectorRigidity` | Prove attainment, strict sector energy and compatibility of the reflected equality cases across cuts. |
| BX09 · exact statement | [main](main.lean) · `target_of_estimates` | Supply lower, upper and equality inputs. The conclusion preserves both volume-zero differences. |
| BX10 · simplicity | [Inventory](Spine/Inventory.lean) · finite multiplicity of nonzero compact eigenvalues | Additional dimension argument, outside the required BX09 conclusion. |

## Principal connections

1. `continuous_sector_integral` uses interval integrability on every compact interval. It permits discontinuous indicator weights.
2. `exists_zero_moments_of_row_cycle` uses the sign of a cyclic permutation on an even number of rows. A single coefficient vector kills all moments at one parameter.
3. `sectorRayleigh` turns sector costs and local mass bounds into a quotient bound. `lower_of_moving_sectors` feeds the selected vector into the actual finite infimum.
4. `steklovEig_upper` takes approximating tuples for every positive tolerance. It avoids assuming attainment among finite trigonometric polynomials.
5. The compact spectral checks and the finite-dimensional eigenvalue ordering check have different hypotheses. Neither supplies the Steklov operator identification.

See [NOTICE-OMA](NOTICE-OMA) for statement provenance.
