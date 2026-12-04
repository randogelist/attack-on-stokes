# B-Tier assembly for the all-dimensions Strong Measureman frontier

The seven Lean endpoints already give a conditional closure. The work below is to supply its physical inputs. For every dimension `d ≥ 2`, domain `Ω ∈ {𝕋ᵈ, ℝᵈ}` and viscosity `ν > 0`, the target is a measurable set of original traces of selected global GGH witnesses, contained in the ordinary global regularity set and of measure one for the prescribed Gaussian law. The first specialization is the unit three-torus. [Conditional closure](ConditionalClosure.lean) · [Frozen target and paper register](../B-Tier-Major-Major/README.md) · [Three-torus plan](../endpoints/T3_STRONG_MEASUREMAN_PLAN.md)

## Companion analytic architecture

[FRONTIERMAN / sectioned GGH / Heisenberg–Ehrenfest (B-Tier)](FRONTIERMAN_GGH_EH_SECTIONED_ARCHITECTURE_B_TIER.txt) gives a common proof route for both domains and every fixed dimension, with exact finite-window trace correspondence, measurable cutoff actions, and a stopped log-amplitude flux test. The required fixed-law coverage/tightness and native realization are still separate obligations. It is a paper companion to E0–E6, not a replacement of the conditional assembly or the registered T3 test.

[Unconditional dimensional lifts (B-Tier)](UNCONDITIONAL_DIMENSIONAL_LIFTS_B_TIER.txt) separates the common all-dimensional theorem package from universal regularity. It derives maximal fronts, global cutoff references, the Fourierman action dichotomy, measurable window sections, physical sectioned GGH isomorphisms, fixed full-support Gaussian laws and the dimensional Ehrenfest alternative without using cross-domain or cross-dimension solvability. The exact remaining Major_Major supplies are fixed-law finite-window coverage and identification with the selected native global GGH model.

## Order of assembly

| Step | Work and handoff | Ready to advance when |
|---|---|---|
| 1 · [E0 shared objects](E0_Objects/README.md) | Fix the physical datum space, the law for each dimension and domain, the selected witness space and its original trace. Identify global unforced regularity for each viscosity. | The same family supplies `μ i`, `M i ν`, measurability of `(M i ν).admitted` and its inclusion in `(M i ν).regular` to both branches. |
| 2W · [E1 finite sections](E1_Sections/README.md) | Construct the finite-window witness and its cost from chart size and strict margin. Prove measurability at every budget, exhaustion at each horizon, and trace-preserving shortening. | E2 can use measurable increasing sections at a fixed horizon and decreasing admitted windows as horizons grow. |
| 3W · [E2 window mass](E2_WindowMass/README.md) | Run node 08 coverage in parallel with either node 06 exact realization or node 07 almost-sure realization. | For each horizon the supremum of the finite-section masses is one. The gap between the all-window event and selected global admission is null under that same law. |
| 4W · [E3 window route](E3_WindowRoute/README.md) | Package the windows, costs, section measurability, global-to-window inclusion, coverage and null gap into `WindowRoute`. | E5 can use the window alternative for this case and viscosity. |
| 2A · [E4 action route](E4_ActionRoute/README.md) | Fix measurable cutoff actions and the breakdown criterion (12). Develop fixed-law tightness (13) and the original-trace lift (14) in parallel. Assemble them at 15. | E5 can use an `ActionRoute` on the same datum space, law and selected model. The direct lift can proceed independently of the window branch. |
| 5 · [E5 frontier](E5_Frontier/README.md) | Supply the common inputs and a proved window **or** action route for every triple. The route can vary with the triple. | `FrontierSchema D μ M` applies to the actual physical family for every `i` and `ν`. |
| 6 · [E6 sparse exceptions](E6_Exceptions/README.md) | Apply the frontier at a chosen case and viscosity. | Both the breakdown set and the regular-but-unadmitted set have measure zero there. The exceptional set may depend on viscosity. |

## First physical application

For the registered torus model, SM-T01–SM-T07 and SM-T10 are already Lean checked. Reuse those declarations for the fixed law, trace, lift and cutoff criterion. The open input on this route is **SM-T08**. With the original QFB horizon and spherical cutoff actions, prove that the fixed Gaussian mass of data whose supremum action exceeds threshold `M` tends to zero as M grows. A positive-mass small-data sector supplies only a partial bound. [Periodic register](../endpoints/STRONG_MEASUREMAN_THEOREMS.md#periodic-first-target) · [Selected physical family](../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean)

1. **Fix the comparison on the unit three-torus.** Start with arbitrary positive viscosity. Identify the prescribed transverse Fourier law with variance `exp(−2|k|²)`, the physical regularity predicate and the initial trace of the selected global witness. Establish measurability for that trace image in the chosen measure space. Record the comparison lemmas so both routes can reuse them. [Fixed-law packet](E0_Objects/B-Tier/node_01_fixed_gaussian.txt) · [Registered torus assembly](../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean)
2. **Pursue either sufficient estimate.** On the window branch, for every horizon and every positive tolerance, exhibit a finite chart union of mass greater than one minus that tolerance. The budget can depend on both. Prove the realization gap separately, including the half-line bounds for any proposed global witness. On the action branch, prove breakdown detection and eventual escape for the physical tests. For each required test, find an increasing cutoff subsequence whose late-cutoff tails vanish as the threshold grows. Also prove that almost every regular datum lifts to the selected global model with its original trace. [Chart coverage](E2_WindowMass/B-Tier/node_08_finite_chart_mass.txt) · [Fixed-law tightness](E4_ActionRoute/B-Tier/node_13_fixed_law_action_estimate.txt) · [Global lift](E4_ActionRoute/B-Tier/node_14_global_regular_trace_lift.txt)
3. **Close the torus specialization.** Verify that the estimates use the law chosen in step 1 and quantify over every positive viscosity. In the registered model, apply `RegisteredTorus.strong_iff_budget_coverage` to SM-T08, or use `strong_iff_finiteGaussian` with its finite-marginal estimate, to derive SM-T09. Combine full admission mass with the checked soundness and measurability proofs for the E5 handoff. Record the concrete Lean declaration and the hypotheses it discharges in the three-dimensional work register. [Torus verification criteria](../endpoints/T3_STRONG_MEASUREMAN_PLAN.md#final-verification)
4. **Extend the coverage of cases.** For whole-space data, specify the Schwartz-valued Gaussian and establish its support. Supply a whole-space route or prove the directed transfer with the hypotheses of node 18. For other dimensions, parameterize the data, action or window estimates, and trace comparison by dimension, or provide a proof by cases covering every `d ≥ 2`. A three-dimensional result supplies only its own instance. [Directed transfer](E4_ActionRoute/B-Tier/node_18_directed_transfer.txt) · [All-dimensions frontier packet](E5_Frontier/B-Tier/node_16_frontier.txt)

## Final Lean handoff

For the proposed native family, assemble the following three proofs with the same `D`, `μ` and `M`. A useful intermediate result for a single triple has the same statements specialized to that triple. Keep any estimate or comparison still assumed visible in its theorem signature.

| Argument to `conditionalClosureOfRoutes` | Required proof |
|---|---|
| `hA` | For every case and viscosity, the selected global trace image is measurable. |
| `hs` | Every admitted trace is ordinary globally regular at that viscosity. |
| `hr` | For every case and viscosity, at least one of `WindowRoute (μ i) (M i ν)` and `ActionRoute (μ i) (M i ν)` holds. |

With the probability instances in scope, apply `StrongMeasureman.AllDimensions.conditionalClosureOfRoutes D μ M hA hs hr`. Its first projection gives the frontier for all cases. Its second projection gives the two null exceptions separately at each case and viscosity. Use `conditionalClosureOfNodes` when providing the seven endpoint proofs explicitly. [Lean entry points](ConditionalClosure.lean)

From `PriorityBase/CanonicalIdentities` in the pinned build environment, run the following targets for the first application and the common assembly.

```sh
lake --no-cache build StrongMeasuremanFixedLaw StrongMeasuremanPhysical +StrongMeasuremanRegisteredTorus
lake --no-cache build StrongMeasuremanAllDimensions
```

When a new physical theorem is added, build its registered module as well. In a separate Lean file, import that module and the public closure, inspect their types with `#check`, and run `#print axioms` on the new theorem. Run that file with `lake env lean`. Check that the conclusion names the prescribed law and selected trace, and that coverage or tightness, realization, measurability and soundness have been discharged for the stated scope. Record a torus, whole-space or all-dimensions result at exactly the scope the declaration proves. [Package targets](../PriorityBase/CanonicalIdentities/lakefile.toml) · [Three-dimensional theorem register](../endpoints/STRONG_MEASUREMAN_THEOREMS.md)

## Paper packet locations

Each endpoint folder contains the full text of its assigned packets in `B-Tier/`. Their numbers and contents match the original stage packets. The dependency register assigns 15 primary tasks and identifies six companions. Nodes 02 and 11 are filed with the shared objects, 10 and 18 with the action route, and 19 and 20 with the consequences. Node 10 supports the longer lift in 14. Node 18 is an optional transfer. The independent questions in 19 and 20 can remain open when the frontier closes. [Machine-readable assignments](../endpoints/MAJOR_MAJOR_SPINE.json)
