# T3 Strong Measureman provider plan

**Canonical endpoint:** `MMSM-F` specialized to `d = 3` and the unit torus  
**Live generic source:** [`B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean)  
**Status:** open

The former `ZERGRUSH` 100-checkpoint notebook and the three dated T3 discussion
notes formerly stored under `codex-meta/` have been completely reread and
merged into this plan, the fixed-law closure record, and the theorem register.
The reported `88/100` count mixed definitions, written derivations, historical
Lean checks, and conditional results. It is therefore retired as a current
closure meter. The exact former text remains recoverable from Git history.

## Exact T3 cell

For the unit three-torus and each positive viscosity `ν`, use the smooth real,
mean-zero, solenoidal data space and one Gaussian law whose real Fourier-mode
variances are `exp (-2 |k|²)`. The law is fixed before `ν`, the horizon, and the
certificate budget vary.

The selected global model must expose:

```text
M.admitted = exact original traces of selected global GGH witnesses
M.regular  = ordinary global regularity in the registered torus class
```

The historical action route used

```text
τ_Q(a) = ‖a‖₂⁴ / (8 π² ν⁵)
Bₙ(a)  = ν⁻³ ∫₀^{τ_Q(a)} ‖∇uₙᵃ(t)‖₂⁴ dt
K(a)   = supₙ Bₙ(a)
```

with spherical cutoff radius `n + 1`. These choices are retained as the
canonical T3 action-provider candidate. They do not by themselves establish
full mass.

## Normalized checkpoint map

| Former checkpoints | Canonical owner | Current disposition |
|---|---|---|
| `01–20` | `T3-C` | Fixed endpoint, covariance, synthesis, and law contracts. Historical source/evidence must be reconnected to current paths. |
| `21–30` | `T3-C` / `T3-A` | Measurability of the native cutoff actions and budget sections. Historical declarations are supporting inputs, not current certification. |
| `31–40` | `T3-N` / `T3-A` | Pathwise action dichotomy and regularity detection. Reconnect the exact declaration and hypotheses before use. |
| `41–50` | `T3-A` | Probability-one reduction to fixed-law action tightness plus a null selected-lift gap. This is the conceptual bridge to `CoverageRoute`. |
| `51–60` | `T3-A` support | Finite reference certificates and Gaussian cylinder estimates. They support, but do not close, the full-mass estimate. |
| `61–70` | `T3-A` | The unresolved analytical core historically called `SM-T08`. |
| `71–90` | `T3-N` and lift gap | Selected finite-window/global witnesses, trace preservation, soundness, event measurability, and the regular-to-selected gap. Historical results require current-source reconnection. |
| `91–100` | T3 specialization and evidence | Current-provider assembly, native work pass, theorem audit, and register closure. |

## T3-C · Cell, fixed law, and measurable event

Instantiate the generic `Model` with:

- the selected exact global torus witness type;
- its original initial trace;
- the ordinary global torus regularity set;
- the fixed Gaussian above;
- measurability of `M.admitted` under that law.

The old checklist records substantial historical construction of the Gaussian,
synthesis, covariance, full support, action measurability, and selected event.
Those claims remain scoped to their exact historical declarations and commits.
The deleted `B-Tier-Major-Major` paths are not live inputs. A current adapter or
migration must name the actual declarations now used by the T3 cell.

## T3-N · Native exact-readout soundness

Construct:

```lean
NativeSpine M
```

whose load-bearing conclusion is:

```lean
M.admitted ⊆ M.regular
```

The former checkpoints `71–90` and the former Helper 2 discussion describe the
selected physical family: exact original traces on finite windows,
trace-preserving restrictions, compatible global realization,
ordinary-solution soundness, measurable admission, and a null
regular-to-selected gap. These are valuable provider inputs, but their old
checks do not certify a current `NativeSpine` or the consolidated one-file
source.

## T3-A · Fixed-law action coverage

The canonical conclusion is exactly:

```lean
CoverageRoute μ M
```

that is:

```lean
μ M.admitted = 1
```

The intended action implementation is `coverage_of_cutoffs`. It needs:

1. physical nonregularity contained in a countable union of infinite-action
   events;
2. nullity of every such event under the same fixed Gaussian law;
3. nullity of `M.regular \ M.admitted`.

The historical checklist reduces item 2 to the fixed-law budget theorem
`SM-T08`. The genuinely open analytical checkpoints are:

| Old ID | Remaining obligation |
|---|---|
| `64` | Control nonlinear production of modes on the observation window, or replace it by validated full-residual certificates. |
| `66` | Combine low- and high-mode errors for arbitrary `ε > 0`, in a valid order of choices. |
| `67` | Obtain a cofinal finite threshold, subsequence, or certified finite union that works at the requested tolerance. |
| `69` | Prove the actual fixed-law tightness or mass-exhaustion statement for the native cutoff actions. |
| `70` | Apply the probability reduction and record the fixed-law full-mass provider for every positive viscosity. |

The written estimate at `ν = 8` and one fixed tolerance is a useful example,
not the quantified theorem. Positive-mass sectors, a changing-law Measureman
result, or finite-cutoff numerical evidence do not establish `CoverageRoute`.

### Exact fixed-law endpoint and sufficient routes

The precise probability endpoint is registered in
[`T3_FIXED_LAW_CLOSURE.md`](T3_FIXED_LAW_CLOSURE.md):

```text
T3_PREFIX_TIGHTNESS(ν)
```

It asks for one finite projected-horizon action threshold whose tail is smaller
than any requested tolerance at arbitrarily late cutoffs.

Three sufficient routes are retained:

```text
T3_RESOLUTION_PASS_MASS
```

uses the coarse-to-fine theorem: one passing cutoff beyond a
threshold-dependent resolution controls every finer original-time budget. Its
open issue is the self-consistent probability pair `n ≥ N(M)`;

```text
T3_CERTIFICATE_MASS_EXHAUSTION
```

uses finite residual certificates, an explicit Gaussian prefix integral, and
an independent omitted-gradient penalty. Its open issue is construction of
sound certificate lists whose masses exhaust one;

```text
T3_CAPPED_BURST_CONCENTRATION
```

uses a high-mass band and measurable nonnegative evolved-surplus observables
`Wₙ`. If `Wₙ < x` implies a common native budget and the capped expectations
`∫ min(Wₙ,x)` are at most `εx` at arbitrarily late cutoffs, the historical
capped-mean theorem gives `T3_PREFIX_TIGHTNESS`. The open issue is concentration
of the evolved nonlinear surplus, not the scalar capped-mean deduction.

The latter route is the unique mathematical contribution recovered from the
former Helper 2 `codex-meta` note. Bounds on burst duration, transfer into low
modes, initial Fourier coordinates, or isolated shear examples do not by
themselves prove the required capped expectation estimate.

## Optional finite-window route

The former finite-window and selected-realization work may instead feed
`coverage_of_sections` or `coverage_of_realization`. That route still needs
full mass of the measurable finite sections on every horizon. A null window
lift gap alone does not provide window mass one.

## T3 specialization

Once `T3-C`, `T3-N`, and one full-mass route are current, the per-cell result is

```text
∀ ν > 0, FrontierAt μ (M ν)
```

constructed from:

```text
measurable admitted event
+ NativeSpine.soundness
+ CoverageRoute
```

This T3 frontier is an input to the all-dimensional family consumed by
`MMSM_of_routes`; a T3 theorem alone does not instantiate the universal MMSM
capstone.

## Remaining assembly and evidence items

The old unchecked checkpoints `92` and `95–100` normalize to:

1. bind the fixed-law full-mass theorem to the identical law, viscosity,
   observation time, cutoff family, and selected global model;
2. construct the current T3 `CoverageRoute` and `FrontierAt` declaration;
3. expose the exact positive-viscosity specialization;
4. obtain an explicitly assigned native E-worker pass for the current source;
5. perform any separately authorized reimport and theorem-level audit;
6. update the theorem register only with matching source-bound evidence.

## Evidence boundary

Historical periodic declarations, the former `88/100` notebook, and the dated
`codex-meta` worker discussions remain historical evidence only. They do not
certify the current model adapter, the one-file MMSM spine, or a final T3
declaration. Keep `T3_STRONG_MEASUREMAN` open until the current analytical
provider and specialization receive matching native diagnostics and the
required later evidence gates.
