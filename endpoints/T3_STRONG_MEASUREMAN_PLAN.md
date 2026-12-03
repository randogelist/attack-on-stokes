# Closing T3_STRONG_MEASUREMAN

**SM-T09 is open.** Fix any viscosity ν > 0 on the unit three-torus. The finish line is a proof that one specified Gaussian law gives probability one to the original traces of the selected exact, global, regular, unforced GGH representatives. The principal source and the 28-entry theorem register give the definitions. [Theorem register](STRONG_MEASUREMAN_THEOREMS.md) · [Endpoint definition, §§1–3 and 9](../B-Tier-Major-Major/Strong_measureman.txt)

## The theorem the pieces must prove

Use the real solenoidal Fourier law with independent coefficients of variance `exp(−2|k|²)`, fixed once on smooth mean-zero fields. Write `datum ω` for the resulting smooth field and `trace g` for the original smooth field represented by a global witness. Use spherical cutoff radius `n+1` and the same datum's QFB horizon `τ_Q = ‖a‖₂⁴/(8π²ν⁵)`. A proof for this covariance establishes this instance. A statement for every covariance would need the corresponding estimates for each law. [Law and conventions](../B-Tier-Major-Major/T3_FixedGaussian.txt)

The checked assembly theorem is `StrongMeasureman.torus_admission_iff_tight_and_null_gap`. Given measurable native actions, sound trace and a measurable trace event in the completed law, it reduces SM-T09 to **both** of these statements. [Native assembly theorem](../B-Tier-Major-Major/StrongMeasuremanTorus.lean)

1. **SM-T08, physical budget.** There is one strictly increasing sequence of cutoffs φ such that for every ε > 0 some finite M satisfies μ(B_{φ(j)}(a,τ_Q(a)) > M) ≤ ε for all sufficiently large j. Here B is the actual normalized fourth-power Galerkin action.
2. **SM-T07, original-trace lift.** The set of ordinarily globally regular draws that lack a representative with exactly that initial datum has μ-measure zero. The representative must belong to the selected global space.

## Assignments and handoffs

| Owner and local branch | First deliverable | Acceptance and handoff |
| --- | --- | --- |
| Helper 1 · `bridge/t3-action-measurability` | SM-T01. Prove measurability of `torusBudgetAction ν hν n ∘ datum` for every n. Start with dependence on the finitely many projected initial coefficients, then compose with the continuous QFB horizon. | Supply the exact `hB` argument of the assembly theorem on the fixed law's sample space. Identify the map from the smooth periodic code to `SmoothDatum` and keep its trace. Send the code and hypotheses to the main worker and Helper 3. |
| Helper 2 · `bridge/t3-global-realization` | SM-T03–07. Identify the selected global witness type, pressure gauge, trace and restriction maps. Starting from the ordinary regular trajectory, realize its finite-window M7 classes with the same trace. | Supply trace soundness, null-measurability of the global trace event, and the null lift gap. For a separately defined global space, prove realization of the compatible family there, including its global norm or admission threshold. If the register does not select a concrete model, identify the exact comparison or selection still required. Send all three outputs to the main worker. |
| Helper 3 · `bridge/t3-gaussian-tail` | SM-T08. Estimate the late-cutoff tail above under the fixed covariance. Track how a bound depends on cutoff, threshold, viscosity and conditioned low modes. | Deliver the quantified tight-subsequence theorem or the equivalent finite-certificate mass exhaustion. An estimate on a sector should state its mass, the uncovered event and the missing uniform estimate. Send the estimate to the main worker for assembly. |
| Main worker · `bridge/t3-strong-measureman` | Construct the named Gaussian in Lean from the independent Fourier series and prove smooth convergence, covariance and full support. Match its datum map to Helper 1’s code. Maintain the native regularity criterion and the finite Fourier certificate route. | Combine the three handoffs, audit the resulting theorem's hypotheses and axioms, run the two Lake targets, and update the register. Keep SM-T09 open until the concrete probability-one statement compiles. |

The main worker can assemble the last implication as soon as these exact arguments are available:

```lean
(StrongMeasureman.torus_admission_iff_tight_and_null_gap
  μ ν hν datum trace hsound hB htrace).2 ⟨htight, hgap⟩
```

Here `μ` is the fixed law (or its independent Gaussian sample law with the specified synthesis as `datum`), `hsound` and `htrace` come from Helper 2, `hB` from Helper 1, `htight` from Helper 3, and `hgap` from Helper 2. If the construction uses a sample law, the main worker also proves that its pushforward is the stated law on smooth fields.

Helpers 2 and 3 can proceed in parallel with Helper 1. Helper 3 can parameterize an intermediate lemma by measurable actions. Helper 2 can work pointwise on regular data before introducing the law. Each branch owner should report the commit, theorem name and signature, build result, and any mathematical premise still needed.

## Results to reuse

- **SM-T02.** The native action dichotomy includes finiteness of each individual cutoff, boundedness before the maximal lifetime, eventual escape at breakdown, and strict QFB restart. `T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP` identifies finite supremum with ordinary global regularity. [Native XRegular theorems](../PriorityBase/CanonicalIdentities/XRegular/StrongMeasuremanBudget.lean)
- **SM-T10.** The fixed-law finite-section identity and its ε characterization are available. The conditional SM-T09 assembly already instantiates them with the native torus actions. [Finite sections](../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean) · [Torus specialization](../B-Tier-Major-Major/StrongMeasuremanTorus.lean)
- **Finite-window GGH admission.** An exact smooth native graph hit is an M7 reference with zero correction and its original trace. One fixed critical radius gives all finite windows for small data. The ordinary smooth-prefix Fourier construction is a B-Tier derivation. A selected chart subfamily needs membership of the constructed chart. [Native atlas](../B-Tier-Major-Major/StrongMeasuremanAtlas.lean) · [Small-data sector](../B-Tier-Major-Major/StrongMeasuremanSmallAtlas.lean) · [Classical prefix to graph](../B-Tier-Major-Major/T3_FiniteWindowLift.txt)
- **SM03.** Equal-trace quotient classes determine a compatible family. `Windows.Realization` states exactly what a separate global space must supply. Under it, the global trace image equals the intersection of window images and each window gap suffices if it is null. [Compatible windows and realization](../B-Tier-Major-Major/StrongMeasuremanWindows.lean)
- **An alternative test for SM-T08.** A passing polynomial reference and residual bound cover a whole H¹ ball, uniformly in the cutoff. The B-Tier exhaustion proof gives a specific target for Helper 3. For each ε > 0, exhibit a finite list whose joint Gaussian lower bound exceeds 1−ε. One passing ball or a list at one fixed tolerance gives partial coverage. [Galerkin certificates and finite Gaussian integrals](../B-Tier-Major-Major/T3_GalerkinCover.txt)

## Final verification

Build `StrongMeasuremanTorus` in `PriorityBase/CanonicalIdentities` and `StrongMeasuremanAtlas` in `LeanCutout/CompilePackets/Spine`. Audit the final declaration with `#print axioms`. Its statement must use the specified law, physical datum and selected global trace, and conclude that the trace event has measure one. The final declaration must discharge the tightness estimate, global comparison and measurability premises. The R³ transfer is independent of this torus target.

Work in the local project worktrees. When integrating into local `main`, check branch ancestry and close merged, idle branches according to the project Git rules. Publication, when requested, goes to the existing remote `main` only.
