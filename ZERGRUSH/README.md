# ZERGRUSH · 100 checkpoints for T3_STRONG_MEASUREMAN

**Target, SM-T09.** For every fixed viscosity ν > 0, prove that a draw from the specified Gaussian on smooth, mean-zero, divergence-free fields on the unit three-torus almost surely has an exact global regular unforced GGH representative with that original trace.

**Current status.** 88/100 checkpoints have the evidence described below. SM-T09 remains open. For the selected periodic family, Lean proves that its failure probability equals the limiting probability of exceeding the native action budget. SM-T08 must show that this limit is zero for each fixed positive viscosity under the specified Gaussian. The count includes definitions, written derivations and conditional results. [Registered torus equivalence](../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean)

**Endpoint closure signal.** When an endpoint is verified and marked closed in the theorem register, the main worker sends `!=!` to every runner with the endpoint ID and verification commit.

**Work in parallel.** Helper 1 owns native measurability (21–30), Helper 2 owns the global lift (71–90), and Helper 3 owns the fixed-law estimate (61–70). The main worker owns the Gaussian construction, proof interfaces, certificate route and final assembly. Each helper hands back a local commit, the exact declaration, its remaining hypotheses and the build or written proof evidence.

**Reading the boxes.** A checked box records the stated deliverable at the evidence level shown. An unchecked box can include work underway on a helper branch. Sections marked **Lean** have locally checked declarations. Sections marked **written** have a mathematical derivation. The published checklist can therefore precede the proof branches it references. [Theorem register](../endpoints/STRONG_MEASUREMAN_THEOREMS.md) · [Endpoint and native-space conventions](../B-Tier-Major-Major/Strong_measureman.txt)

## 01–10 · Agree on the endpoint

**Main worker** · Registry and interface. [Theorem register](../endpoints/STRONG_MEASUREMAN_THEOREMS.md) · [Endpoint definition](../B-Tier-Major-Major/Strong_measureman.txt)

1. [x] Identify the target as SM-T09 in the supplementary theorem register.
2. [x] Fix the unit three-torus, zero forcing, positive viscosity ν, and smooth real, mean-zero, solenoidal initial fields.
3. [x] Fix the event to be measured: the initial datum of the draw equals the trace of an exact global regular GGH representative.
4. [x] Choose the single Gaussian covariance with real Fourier coefficient variances exp(−2|k|²). Use the same law at every threshold.
5. [x] Fix the physical cutoff convention to the sphere of radius n+1.
6. [x] Fix the observation time to the original datum’s τ_Q(a) = ‖a‖₂⁴/(8π²ν⁵).
7. [x] Write the nonnegative cutoff action as Bₙ(a) = ν⁻³ ∫₀^{τ_Q(a)} ‖∇uₙᵃ(t)‖₂⁴ dt.
8. [x] Set K(a) = supₙ Bₙ(a) and record the ordinary regularity event Reg.
9. [x] Identify the two mathematical obligations: SM-T08 for the physical budget and SM-T07 for original-trace admission.
10. [x] Pin the final Lean interface `torus_admission_iff_tight_and_null_gap` with its measurability and trace-soundness hypotheses.

## 11–20 · Construct the fixed Gaussian law

**Main worker** · SM-T01, law and synthesis. The fixed product Gaussian, smooth-field convergence, pushforward, centered Gaussian projections and physical covariance passed the normal `StrongMeasuremanFixedLaw` build and an independent 15-declaration axiom audit at `eb6286d`. Full support, nondegeneracy, lifetime measurability and positive small-budget sectors passed the expanded 9,061-job build and 28-declaration reimport at `1dc3537`. [Native field law](../B-Tier-Major-Major/StrongMeasuremanFixedLaw.lean) · [Written construction](../B-Tier-Major-Major/T3_FixedGaussian.txt)

11. [x] Specify the half-lattice and two transverse polarizations per nonzero frequency in a real sine/cosine basis. **Written.**
12. [x] Check orthonormality, completeness and the resulting covariance eigenvalues on the solenoidal fields. **Written.**
13. [x] Prove summability of the expected squared Gaussian Fourier coefficients at every Sobolev order. **Written.**
14. [x] Deduce simultaneous almost-sure convergence at all integer Sobolev orders and smoothness of the synthesized field. **Written.**
15. [x] Show each continuous linear functional has a centered Gaussian pushforward. **Written.**
16. [x] Prove nondegeneracy and positive mass for every nonempty open set in the smooth topology. **Written.**
17. [x] Define the specified Fourier synthesis on the product Gaussian sample space in Lean, including a value on the null exceptional set. **Lean.** `TorusGaussian.synthesis` uses the totalized series in the smooth code, and `ae_hasSum_synthesis` proves genuine convergence for the fixed sample law.
18. [x] Prove that the synthesis is measurable into the smooth periodic field code and yields the original `SmoothDatum`. **Lean.** `measurable_synthesis` and `datum_apply` identify the measurable code and its exact original physical field.
19. [x] Identify the Lean pushforward law with the stated covariance and prove its full support and nondegeneracy. **Lean.** The law `TorusGaussian.fieldLaw` has the specified physical Fourier covariance, full support in the smooth topology, and positive variance under every nonzero continuous real linear functional. [Full support and nondegeneracy](../B-Tier-Major-Major/StrongMeasuremanFullSupport.lean) · [Physical covariance](../B-Tier-Major-Major/StrongMeasuremanFixedLaw.lean)
20. [x] Deliver the named law, synthesis map and pushforward identity for the final theorem. **Lean.** `fieldLaw` is the pushforward by `synthesis`. `map_dual_fieldLaw`, `fieldLaw_joint_fourierReadouts` and `fieldLaw_fourier_covariance` identify its Gaussian observations. Checkpoint 19 records the full-support proof.

## 21–30 · Make the native actions measurable

**Helper 1** · SM-T01, action handoff to Main and Helper 3. Helper 1 owns the Lean handoff on `bridge/t3-action-measurability`. The written finite-dimensional argument appears in `T3_FixedGaussian.txt`.

21. [x] Identify the projected initial coefficients for each native spherical Galerkin equation. **Written.**
22. [x] Use the finite-dimensional energy identity to put all paths from a bounded coefficient ball in one bounded ball on a finite window. **Written.**
23. [x] Derive continuous dependence on the projected coefficients and time from the polynomial Galerkin vector field. **Written.**
24. [x] Prove continuity of the finite-cutoff fourth-power integrand in those coefficients and time. **Written.**
25. [x] Prove continuity of its integral when both datum and nonnegative upper time vary, including an upper time of zero. **Written.**
26. [x] Show the QFB time is continuous in the smooth topology and K is lower semicontinuous as a countable supremum. **Written.**
27. [x] Provide a compiled adapter from the chosen smooth data code to measurable physical evaluations of the original field. **Lean.** `measurable_periodicCodeDatum_eval` and `periodicCodeDatum_apply` apply to the original field.
28. [x] Verify in Lean that the measurable finite-dimensional trajectory is the canonical native path used in `torusBudgetAction`. **Lean.** `measurable_galerkinState` and `measurable_torusAction` apply to the native canonical path.
29. [x] Deliver `∀ n, Measurable (torusBudgetAction ν hν n ∘ datum)` for the chosen synthesis. Include the local commit and axiom audit. **Lean.** `TorusGaussian.measurable_budgetAction` applies to the actual product Gaussian sampler at its own QFB time.
30. [x] Instantiate measurability of K and its finite sections on that same sample space for the closing proof. **Lean.** `TorusGaussian.measurable_budget` and `measurableSet_budgetSection` use that same sampler.

## 31–40 · Identify ordinary regularity path by path

**Main worker** · SM-T02, native Lean proofs. Local declaration `AttackOnStokes.XRegular.T3_NATIVE_ACTION_DICHOTOMY` in `XRegular/StrongMeasuremanBudget.lean`.

31. [x] Produce a native maximal classical front for each smooth datum.
32. [x] Identify infinite maximal lifetime with ordinary global regularity `Regular3`.
33. [x] Prove each individual spherical cutoff action is finite on a finite nonnegative horizon.
34. [x] Bound the late cutoff actions on every closed window strictly before the maximal lifetime.
35. [x] Use finiteness of the remaining early actions to bound the supremum over all cutoffs on that window.
36. [x] Prove eventual escape above every finite threshold for horizons at or beyond a finite maximal lifetime.
37. [x] Apply the strict QFB restart implication at the original datum’s own waiting time.
38. [x] Conclude `T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP` for the native torus family.
39. [x] Derive convergence of the actual action sequence to infinity for every infinite-budget datum.
40. [x] Audit the assembled declaration `T3_NATIVE_ACTION_DICHOTOMY` in the pinned Lean toolchain.

## 41–50 · Reduce probability one to an estimate

**Main worker** · SM-T10 and the SM-T08 interface, native Lean proofs. Local declarations in `StrongMeasuremanFiniteSections.lean` and `StrongMeasuremanTorus.lean`.

41. [x] Show that the increasing integer budget sections exhaust the finite-budget event.
42. [x] Identify the limit of μ(K > M) with μ(K = ∞).
43. [x] Identify the limit of the finite-section admission gaps with the mass of finite-budget, unadmitted data.
44. [x] Prove that these two limiting masses add to the total failure probability for a sound measurable trace event.
45. [x] Characterize full admission by finite sections carrying admitted mass at least 1−ε for every ε > 0.
46. [x] Prove that almost-sure finiteness supplies one threshold controlling every cutoff at a given tolerance.
47. [x] Prove the converse from eventual action escape and tightness along one strictly increasing subsequence.
48. [x] Instantiate that equivalence for `Regular3` and the actual datum-dependent torus actions.
49. [x] Define the trace event by exact equality to the draw’s smooth datum.
50. [x] Prove the conditional assembly theorem using a tight subsequence and a null lift gap for this same event.

## 51–60 · Give Helper 3 finite certificates to test

**Main worker** · SM-T08, written Fourier certificate route. The estimates, exhaustion and prefix integral are derived in the local `T3_GalerkinCover.txt`. The examples are in `T3_FixedGaussian.txt`. This route is sufficient; a direct tightness proof also closes SM-T08.

51. [x] Define a finite, real, divergence-free polynomial reference path and its full projected NSE residual.
52. [x] Bound the nonlinear error pairing by an explicit torus constant independent of the cutoff.
53. [x] Control both mixed convection terms on an H¹ neighborhood of the reference.
54. [x] Derive a residual and initial-error inequality that excludes a first crossing of the enstrophy threshold.
55. [x] Put the original QFB time of every datum in the ball strictly inside the certified comparison window.
56. [x] Use the energy identity for the remaining low cutoffs to obtain one finite budget for the entire ball.
57. [x] Show that every globally regular datum lies in a passing rational reference ball by smooth approximation on a larger window.
58. [x] Reduce the probability of a finite union of such balls to a finite Gaussian integral and a controlled independent tail.
59. [x] Establish positive-mass examples around zero and around arbitrarily large individual shear data, each with a stated finite budget.
60. [x] Prove the certificate criterion: fixed-law coverage is equivalent to finite lists whose joint lower bounds approach one.

## 61–70 · Prove the fixed-law budget

**Helper 3** · SM-T08, open analytical estimate. Record partial estimates and their remaining error on `bridge/t3-gaussian-tail`. Finite-cutoff or single-tolerance numerical evidence is a partial result.

61. [x] Choose a route for the missing upper bound on the failure mass. Either control native actions directly or produce high-mass certified lists. **Written and Lean.** The direct route uses physical finite-cutoff actions evaluated at the projected waiting time.
62. [x] For that route, specify the measurable finite-dimensional event being estimated and its dependence on n and the original draw. **Written and Lean.** `torus_prefix_tail_eq_marginal` specifies the finite-coordinate event, with a matching-coordinate hypothesis for computing its marginal.
63. [x] Bound the error from omitted modes, including any change from a projected datum’s QFB time to the original time. **Lean.** `tendsto_torusBudgetAction_sub_prefix` gives vanishing error on each smooth datum.
64. [ ] Control nonlinear production of modes during the physical observation window, or account for it by validated full residuals. **Partial, Lean.** A passing coarse action and an explicit resolution inequality control all finer cutoffs on the observed window under initial energy and Sobolev caps. The fixed Gaussian passing probability at that resolution remains open. [Coarse-to-fine stability](../B-Tier-Major-Major/StrongMeasuremanCutoffStability.lean)
65. [x] Give a bound on the probability of the uncovered low-mode configurations under the one fixed Gaussian. **Written.** The finite Gaussian low-mode probability bounds the uncovered mass. At ν = 8 the written estimate gives μ(K > 92) ≤ 3 exp(−100). An arbitrary tolerance at every positive viscosity is still required. [Fixed Gaussian estimate, §7](../B-Tier-Major-Major/T3_CylinderActions.txt)
66. [ ] Combine the low- and high-mode errors at an arbitrary requested ε > 0, with explicit order of choices.
67. [ ] Obtain a finite threshold independent of all sufficiently late indices of the chosen subsequence, or a certified union with mass above 1−ε.
68. [x] Check that the quantifiers give one increasing subsequence valid for all tolerances, or apply the equivalent mass-exhaustion theorem. **Lean.** `TorusGaussian.regular_ae_iff_frequently_small_prefix` proves the equivalent quantifier test on the fixed sampler. Proving the small probabilities required by this test is checkpoint 69.
69. [ ] Deliver a verified proof of `htight` for the specified law using the actual torus cutoff actions.
70. [ ] Apply the native probability reduction and record SM-T08 for this covariance and viscosity.

## 71–80 · Admit the original trace on finite windows

**Helper 2 with Main worker** · SM-T03, SM-T04 and SM-T06. Local `StrongMeasuremanAtlas.lean`, `StrongMeasuremanSmallAtlas.lean` and `T3_FiniteWindowLift.txt` distinguish exact chart proofs from the written physical identification.

71. [x] Derive the projected Fourier evolution and pressure normalization for a smooth classical prefix. **Written.**
72. [x] Encode the initial datum and physical forcing at orders 1/2 and −1/2 in the periodic Stokes coordinates. **Written.**
73. [x] Identify the same classical prefix with the signed Duhamel graph hit on its closed window. **Written.**
74. [x] Construct a strict M7 chart at an exact smooth native graph hit, using the registered derivative inverse and zero correction. **Lean.**
75. [x] Prove openness and measurability of the selected strict-atlas trace event when the heat lift is continuous. **Lean.**
76. [x] Prove one positive critical radius gives the original trace in the zero-reference chart on every finite horizon. **Lean.**
77. [x] Verify the physical smooth-prefix to native graph conversion for arbitrary regular data in Lean, or an almost-sure substitute sufficient for this law. **Lean.** `PhysicalHit.prefix_hit` realizes every classical front on a strictly shorter positive closed window. `orbit_hit` uses the actual global orbit at every finite horizon. [Physical graph equation](../B-Tier-Major-Major/StrongMeasuremanPhysicalHit.lean)
78. [x] Verify that the representatives used in the lift belong to the actually selected chart family and recover the same initial field. **Lean.** PhysicalFamily.ofFront constructs a strict representative centered on the actual prefix, with zero correction and the original readout.
79. [x] Supply trace-preserving restriction between the selected windows and ordinary-solution agreement on their overlap. **Lean.** PhysicalFamily.windows shortens the same front. Windows.read_restrict and restrict_comp preserve the quotient readout. PhysicalSelection.agree_on_overlap gives equality of velocity and normalized pressure.
80. [x] Deliver the finite-window null gap for each positive integer horizon, or discharge the stronger direct global lift at checkpoint 90. **Lean.** RegisteredTorus.T3_GGH_WINDOW_NULL_GAP proves this for each horizon and every positive viscosity.

## 81–90 · Produce the selected global witness

**Helper 2 and main worker** · SM-T05 and SM-T07. The selected family carries a single ordinary unforced trajectory through the compatible strict M7 classes. [Physical family](../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean) · [Window events](../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean)

81. [x] Identify the precise global GGH witness type used for SM-T09 and its trace into smooth torus fields. **Lean.** The selected §9 model is PhysicalFamily.Global hν with PhysicalFamily.trace. Its windows are indexed by n ≥ 0 and end at n+1.
82. [x] Formalize the quotient by equality of the initial readout and prove that its trace is injective. **Lean.**
83. [x] Construct a compatible quotient family from membership in every window trace image and prove composition of restrictions. **Lean.**
84. [x] Prove that a separately selected global space satisfying `Windows.Realization` has precisely the intersection of window trace images. **Lean.**
85. [x] Under that realization, prove the regular global gap is the union of the regular window gaps. **Lean.**
86. [x] Discharge the selected model’s global membership conditions, including any required half-line norm or raw-witness compatibility. **Lean.** PhysicalFamily.coordinate_matches_center identifies every selected center with the same half-line Stokes trace and force. PhysicalCoordinate.ofOrbit supplies the physical coordinate.
87. [x] Construct a global witness for the relevant compatible families in that model, or prove a direct almost-sure global realization. **Lean.** PhysicalFamily.realization constructs a global witness for every compatible family. PhysicalFamily.agrees identifies its trajectory on each closed window.
88. [x] Prove that every selected global representative reads out to an ordinary regular solution with its original trace. **Lean.** PhysicalFamily.Global.solution and PhysicalFamily.trace give an ordinary global solution with the common initial field. PhysicalFamily.center_decodes identifies its velocity in every selected chart.
89. [x] Supply null-measurability of the selected global trace event for the fixed law using its verified realization or a direct proof. **Lean.** RegisteredTorus.measurableSet_admitted proves Borel measurability on the smooth-field space carrying fieldLaw.
90. [x] Deliver `hgap`: the mass of globally regular draws without a selected global representative is zero. **Lean.** RegisteredTorus.T3_GGH_ALMOST_SURE_LIFT proves the required zero mass. PhysicalFamily.range_trace_eq_regular proves equality of the underlying sets.

## 91–100 · Close and register SM-T09

**Main worker** · Assembly and acceptance. The endpoint remains open until checkpoint 100 has reviewable evidence.

91. [x] Verify Helper 1’s measurable-action theorem on the exact sample space and synthesis used in the endpoint statement. **Lean.** The concrete `measurable_budgetAction` with `TorusGaussian.datum` passed the normal Lake build and independent axiom audit at `eb6286d`.
92. [ ] Verify Helper 3’s tightness or mass-exhaustion theorem for that identical law, viscosity and QFB time.
93. [x] Verify Helper 2’s trace soundness, event measurability and null-gap outputs for the same selected global witness type. **Lean.** RegisteredTorus.strong_iff_budget_coverage discharges the trace and measurability inputs at each positive viscosity.
94. [x] Check all data conversions preserve the original smooth field, through both Gaussian synthesis and the GGH readout. **Lean.** PhysicalFamily.field_event_eq_regular uses periodicCodeDatum on both sides. RegisteredTorus.strong_iff_finiteGaussian uses the actual synthesis, retained Fourier coordinates and fixed Gaussian law.
95. [ ] Instantiate `torus_admission_iff_tight_and_null_gap` with the concrete proofs and derive probability one for the sample trace event.
96. [ ] Transport that conclusion along the proved Gaussian synthesis law to probability one on smooth periodic fields.
97. [ ] Expose the final native declaration with the fixed covariance and the registered viscosity quantifier.
98. [ ] Build the final declaration through its normal Lake target, then reimport it in a separate Lean check.
99. [ ] Audit its axioms and premises, verifying that tightness, GGH realization and measurability have all been discharged.
100. [ ] Mark SM-T09 closed in the theorem register with the verified declaration, exact commit and build evidence.
