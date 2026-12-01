# Detailed bridge index

47 bridge dossiers; static indexing only, no proof closure.

[Source headers](BRIDGE_SIGNATURE_INDEX.json) · [Machine-readable dossiers](BRIDGE_DETAIL_INDEX.json)

- [M4.1 GGH_NATIVE_STOKES_HILBERT](#m41)
- [M4.2 GGH_NATIVE_DUHAMEL_RESPONSE](#m42)
- [M4.3 GGH_NATIVE_BOUNDED_LAYER_CONTINUATION](#m43)
- [M4.4 GGH_NATIVE_HORIZON_ADAPTER](#m44)
- [M4.5 GGH_SMOOTH_CORE_CALIBRATION](#m45)
- [M3.1 GGH_EXACT_GRAPH_REGULARITY](#m31)
- [M3.2 GGH_REGULARITY_HORIZON_COMPATIBILITY](#m32)
- [M1.1 GGH_SMOOTH_READOUT_RESTRICTION](#m11)
- [M1.2 GGH_QUOTIENT_RETRACTION_SURJECTION](#m12)
- [M2.1 GGH_SMOOTH_QUOTIENT_READOUT](#m21)
- [M2.2 GGH_EXACT_ADMITTED_READOUT](#m22)
- [M2.3 GGH_ADMITTED_INJECTIVITY](#m23)
- [M5.1 GGH_SMOOTH_SOLENOIDAL_FRECHET_LIE](#m51)
- [M5.2 GGH_NATIVE_SMOOTH_ATLAS_RESPONSE](#m52)
- [M5.3 GGH_TRANSPORTED_TANGENT_LIE_METRIC](#m53)
- [M6.1 GGH_SMOOTH_REFERENCE_HILBERT_DENSITY](#m61)
- [M6.2 GGH_LOCAL_TANGENT_HILBERT_DENSITY](#m62)
- [M6.3 GGH_ADMITTED_SMOOTH_DATA_DENSITY](#m63)
- [M6.4 GGH_OPEN_RADIAL_COMPONENTS_COUNTABLE](#m64)
- [M6.5 GGH_ACCESSIBLE_ENDPOINTS_BOREL](#m65)
- [M6.6 GGH_FINITE_SECTION_NULL_FRONTIER](#m66)
- [M6.7 GGH_NULL_FRONTIER_UNBOUNDED_WITNESSES](#m67)
- [DU01 GGH_MISSING_DATUM_FIRST_OBSTRUCTION](#du01)
- [DU02 GGH_CONSTRUCTIVE_IFF_NOT_OBSTRUCTIVE](#du02)
- [DU03 GGH_GLOBAL_BRANCH_ASSEMBLY](#du03)
- [EH01 GGH_NORMALIZED_EHRENFEST_GENERATOR](#eh01)
- [EH02 GGH_EHRENFEST_EXPECTATION_IDENTITY](#eh02)
- [EH03 GGH_ARITHMETIC_ESCAPE_EQUIVALENCE](#eh03)
- [EH04 GGH_EHRENFEST_INFINITE_FLUX_OBSTRUCTION](#eh04)
- [EH05 GGH_EHRENFEST_OSGOOD_BRANCH_EQUIVALENCE](#eh05)
- [M9.1 FDSN_FORCED_GRAPH_IDENTITY](#m91)
- [M9.2 FDSN_ADDITIVE_ACTION_AND_FIBRES](#m92)
- [M9.3 FDSN_EXPLICIT_REGULAR_WITNESSES](#m93)
- [M9.4 FDSN_PINNED_R3_T3_SINGULAR_SEEDS](#m94)
- [M9.5 FDSN_PERIODIC_ALL_DIMENSIONAL_SUSPENSION](#m95)
- [M9.6 FDSN_R3_CYLINDRICAL_TRANSFER](#m96)
- [M9.7 FDSN_PREFIX_SINGULAR_FAMILIES](#m97)
- [M9.8 FDSN_TRANSVERSE_FLAT_RESIDUAL_LIFT](#m98)
- [M10.1 FORCED_CRITICAL_DIRECTIONAL_ENERGY](#m101)
- [M10.2 FORCED_INTRINSIC_ACTION_CONTINUATION](#m102)
- [M10.3 FORCED_UNIT_COMPENSATION_IDENTITY](#m103)
- [M10.4 FORCED_TERMINAL_TRACE_ONE](#m104)
- [M10.5 FORCED_FDSN_TERMINAL_HERGLOTZ_INVARIANCE](#m105)
- [M10.6 FORCED_CLOSED_CRITICAL_ADMISSION_BUDGET](#m106)
- [M11.1 PC_FINITE_FK_UNIT_ROOT](#m111)
- [M11.2 PC_SHARPNESS_LIMIT](#m112)
- [M11.3 PC_GGH_STRUCTURAL_UNIT_GATE](#m113)

## M41

**M4.1 — GGH_NATIVE_STOKES_HILBERT**

Actual Stokes initial/forcing Hilbert sum, completeness, Fourier/Bochner realization and trace.

**Prerequisites:** Independent core / external adapter.

**Scope:** Construct actual finite-horizon Stokes coordinates and onto isometry, not merely an abstract Hilbert completion.

1. Construct weighted real solenoidal Fourier Hilbert coordinates, including low frequencies.
2. Solve smooth finite-mode forced Stokes and prove uniform time/space graph estimates.
3. Complete by L² approximation; identify weak derivative, continuous trace, uniqueness and onto scaled isometry.

**Sources:**

- [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean) — Abstract heat/zero-trace split; native Fourier/Bochner realization remains open.
  - [`AttackOnStokes.criticalHeat_zeroTrace_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L42-L43)
  - [`AttackOnStokes.criticalHeat_normSq_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L54-L56)
  - [`AttackOnStokes.criticalDuhamelGraph_add`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L84-L87)
- [L_MODES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean) — Finite real spectral modes; primitive and completion must be calibrated.
  - [`AttackOnStokes.GGH_FINITE_SPECTRAL_STOKES_DIFFERENTIAL`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L183-L193)
  - [`AttackOnStokes.GGH_STOKES_INHOMOGENEOUS_ENERGY_BUDGET`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L234-L246)
  - [`AttackOnStokes.GGH_STOKES_FORCED_MODE_CONSTRUCTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L295-L299)
- [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Native periodic Fourier foundation; weights, solenoidality and graph completion remain.
  - [`UnitAddTorus.span_mFourier_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L134-L135)
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
- [ML_L2](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean) — Hilbert L2 module.
  - [`MeasureTheory.memLp_two_iff_integrable_sq_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L45-L46)
  - [`MeasureTheory.L2.inner_def`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L137-L137)
  - [`MeasureTheory.L2.innerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L190-L190)
  - [`MeasureTheory.L2.integrable_inner`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L172-L172)
- [ML_LP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean) — Lp foundation and continuity/completeness interfaces.
  - [`MeasureTheory.Lp.norm_toLp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L241-L241)
  - [`MeasureTheory.Lp.eq_zero_iff_ae_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L304-L304)
  - [`MeasureTheory.MemLp.continuousLinearMap_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L677-L680)
- [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) — Bochner integral foundation.
  - [`MeasureTheory.integral_add`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L237-L238)
  - [`MeasureTheory.integral_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L261-L262)
  - [`MeasureTheory.integral_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L275-L276)
  - [`MeasureTheory.integral_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L246-L247)
  - [`MeasureTheory.norm_integral_le_integral_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L934-L934)
- [MB_HEAT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean) — Heat trajectory Bochner/energy supply.
  - [`MethbokeAddon.QuasiFeffermanA.HeatTrajectory.heatTrajectory_stronglyMeasurable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean#L125-L126)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTrajectory.heatTrajectory_laplacian_stronglyMeasurable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean#L131-L133)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTrajectory.heatTrajectory_norm_sq_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean#L156-L159)
- [Q_FOURIER](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean) — Physical periodic Fourier and critical half-order infrastructure.
  - [`QuasiFeffermanB.physicalEnergy_eq_toLp_norm_sq`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L19-L21)
  - [`QuasiFeffermanB.datumFourierCoeff_tendsto_of_L2`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L55-L62)
  - [`QuasiFeffermanB.physicalH1_cutoff_bounds`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L72-L75)
  - [`QuasiFeffermanB.physicalH1_mem_halfSobolev`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L241-L244)
- [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) — Physical periodic trace; transfer to exact GGH graph requires calibration.
  - [`QuasiFeffermanB.ENERGY_PHYSICAL_STRONG_INITIAL_TRACE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L38-L44)
  - [`QuasiFeffermanB.energyPhysicalVelocityL2_initial`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L14-L16)
- [MB_HIST_HEAT_TIME](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean) — Historically audited H1 free-heat input, positive-time H2 output, no H2 trace at t=0. Need forced critical H^(s-1) -> graph X_T adapter.
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_memLp_two`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L324-L326)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_enstrophy_dissipation`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L284-L288)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_norm_sq_integral_le`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L333-L336)
- [MB_HIST_HEAT_TRAJ](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean) — Audited free-heat strong measurability and positive-time H2 norm bound.
  - [`MethbokeAddon.QuasiFeffermanA.HeatTrajectory.heatTrajectory_stronglyMeasurable`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean#L125-L126)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTrajectory.heatTrajectory_norm_sq_le`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean#L156-L159)
- [ML_FOURIER_TORUS_EXT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Actual torus Fourier density, orthonormality and scalar Parseval. Vector, solenoidal and weighted Sobolev realizations remain.
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
  - [`UnitAddTorus.hasSum_sq_mFourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L301-L302)
- [ML_FOURIER_RN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean) — Actual complex Hilbert-valued Euclidean L² Fourier isometry; real conjugacy and divergence-free weighted subspaces need adapters.
  - [`MeasureTheory.Lp.fourierTransformₗᵢ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L50-L50)
  - [`MeasureTheory.Lp.norm_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89-L89)
  - [`MeasureTheory.Lp.inner_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L93-L93)
- [ML_LP_COMPLETE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean) — CompleteSpace of Lp under complete value space and 1 ≤ p. This is completion infrastructure, not a Stokes graph trace theorem.
  - [`MeasureTheory.Lp.instCompleteSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean#L378-L378)
- [ML_FTC_PRIMITIVE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — Classical interval primitive under integrability and continuity hypotheses; use smooth approximation, not an unjustified everywhere derivative of L² forcing.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1140-L1142)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)
- [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean) — Scalar absolutely-continuous FTC and product law; general vector-valued weak-time derivative realization remains.
  - [`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L225-L227)
  - [`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L245-L248)
- [MB_DUHAMEL_INT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean) — Physical 3D heat integral with L² forcing and continuous L² output; not forced maximal regularity at critical Sobolev weights.
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_integrand_aestronglyMeasurable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L80-L83)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_integrand_intervalIntegrable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L117-L121)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_ae_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L137-L141)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_norm_le_sqrt_horizon`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L211-L216)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_continuousOn`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L306-L309)
- [MB_LERAY_SYMBOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean) — Actual 3D Leray symbol algebra and norm bound; prove dimension-general scalar-weighted multiplier and zero-frequency conventions.
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_formula`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L41-L43)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.norm_leraySymbol_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L69-L70)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_idempotent`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L79-L80)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_eq_self_iff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L87-L88)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L93-L94)
- [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean) — 3D physical L² solenoidality and Fourier-transverse characterization. Not a complete all-dimensional Sobolev projection theorem.
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.solenoidal_iff_fourier_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L271-L273)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_eq_self_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L281-L282)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_range_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L287-L288)

**Structural references:** None.

**Remaining interface:** WR05C: complete weighted solenoidal Fourier/Bochner graph and native trace; Rn low frequencies and n=2 separately.

**Status:** NOT_RUN.

## M42

**M4.2 — GGH_NATIVE_DUHAMEL_RESPONSE**

Calibrate Sobolev product, Stokes causality, local smallness, partition and bounded two-sided response.

**Prerequisites:** M4.1.

**Scope:** Calibrate the symmetric Duhamel operator, critical product estimate, finite causal cuts, and bounded inverse.

1. Prove critical product and L⁴ time interpolation; construct signed symmetric retarded Q.
2. Split forcing into orthogonal causal time cells with small diagonal action.
3. Apply triangular inverse; bound inverse uniformly on bounded graph balls using bounded action and cell count.

**Sources:**

- [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Finite causal inverse, not a native Stokes proof.
  - [`AttackOnStokes.GGH_FINITE_CELL_INVERSE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L548-L553)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L625-L631)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L642-L648)
  - [`AttackOnStokes.GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L811-L813)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L866-L871)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean) — Abstract heat/zero-trace split; native Fourier/Bochner realization remains open.
  - [`AttackOnStokes.criticalHeat_zeroTrace_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L42-L43)
  - [`AttackOnStokes.criticalHeat_normSq_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L54-L56)
  - [`AttackOnStokes.criticalDuhamelGraph_add`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L84-L87)
- [MB_DUHAMEL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean) — H1/L2 native candidate; critical all-dimensional graph adapter pending.
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_norm_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L96-L97)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_zero_trace`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L102-L104)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_toLp_apply`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L110-L113)
- [ML_ORTHO](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/PiL2.lean) — Finite orthogonal decomposition candidate.
  - [`DirectSum.IsInternal.isometryL2OfOrthogonalFamily`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L243-L246)
- [ML_LP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean) — Lp foundation and continuity/completeness interfaces.
  - [`MeasureTheory.Lp.norm_toLp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L241-L241)
  - [`MeasureTheory.Lp.eq_zero_iff_ae_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L304-L304)
  - [`MeasureTheory.MemLp.continuousLinearMap_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L677-L680)
- [Q_FOURIER](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean) — Physical periodic Fourier and critical half-order infrastructure.
  - [`QuasiFeffermanB.physicalEnergy_eq_toLp_norm_sq`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L19-L21)
  - [`QuasiFeffermanB.datumFourierCoeff_tendsto_of_L2`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L55-L62)
  - [`QuasiFeffermanB.physicalH1_cutoff_bounds`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L72-L75)
  - [`QuasiFeffermanB.physicalH1_mem_halfSobolev`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L241-L244)
- [MB_HIST_HEAT_TIME](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean) — Historically audited H1 free-heat input, positive-time H2 output, no H2 trace at t=0. Need forced critical H^(s-1) -> graph X_T adapter.
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_memLp_two`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L324-L326)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_enstrophy_dissipation`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L284-L288)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_norm_sq_integral_le`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L333-L336)
- [ML_LP_COMPLETE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean) — CompleteSpace of Lp under complete value space and 1 ≤ p. This is completion infrastructure, not a Stokes graph trace theorem.
  - [`MeasureTheory.Lp.instCompleteSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean#L378-L378)
- [MB_DUHAMEL_INT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean) — Physical 3D heat integral with L² forcing and continuous L² output; not forced maximal regularity at critical Sobolev weights.
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_integrand_aestronglyMeasurable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L80-L83)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_integrand_intervalIntegrable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L117-L121)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_ae_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L137-L141)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_norm_le_sqrt_horizon`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L211-L216)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_continuousOn`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L306-L309)
- [MB_LERAY_SYMBOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean) — Actual 3D Leray symbol algebra and norm bound; prove dimension-general scalar-weighted multiplier and zero-frequency conventions.
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_formula`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L41-L43)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.norm_leraySymbol_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L69-L70)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_idempotent`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L79-L80)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_eq_self_iff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L87-L88)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L93-L94)
- [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean) — 3D physical L² solenoidality and Fourier-transverse characterization. Not a complete all-dimensional Sobolev projection theorem.
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.solenoidal_iff_fourier_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L271-L273)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_eq_self_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L281-L282)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_range_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L287-L288)

**Structural references:** HV_GRAM.

**Remaining interface:** Prove native critical Sobolev product, causal cuts, diagonal smallness and bounded two-sided response.

**Status:** NOT_RUN.

## M43

**M4.3 — GGH_NATIVE_BOUNDED_LAYER_CONTINUATION**

Small-data seed, finite-horizon regularity openness, uniform bounded-layer response and strong readout/closure.

**Prerequisites:** M4.2, M4.5.

**Scope:** Small-data ball, openness, bounded-layer continuation and exact native strong readout; no universal bound.

1. Construct small-data fixed point and local inverse chart.
2. Prove native strong lifting and openness of admission.
3. Use midpoint identity and uniform inverse bound to make bounded witness sequences Cauchy; identify limit and trace.

**Sources:**

- [L_ADMIT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean) — Abstract gauge majorants, not global coverage.
  - [`AttackOnStokes.criticalAdmission_of_momentBound`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L21-L24)
  - [`AttackOnStokes.criticalAdmission_ballMajorant`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L40-L42)
  - [`AttackOnStokes.criticalAdmission_lipschitzMajorant`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L49-L52)
- [L_RESPONSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean) — Abstract strict-response graph hit.
  - [`AttackOnStokes.criticalResponse_fixedPoint`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L15-L19)
  - [`AttackOnStokes.criticalResponse_targetHit`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L93-L95)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Finite causal inverse, not a native Stokes proof.
  - [`AttackOnStokes.GGH_FINITE_CELL_INVERSE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L548-L553)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L625-L631)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L642-L648)
  - [`AttackOnStokes.GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L811-L813)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L866-L871)
- [Q_ADMIT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean) — Admission theorem; exact spectral/caloric premises must be supplied.
  - [`QuasiFeffermanB.EXACT_H1_ADMISSION_OF_SPECTRAL_CALORIC_BUDGET`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean#L18-L29)
- [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Conditional H1 continuation; not a universal critical bound.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Audited physical equation/trace once a compatible LocalSobolevFlow is supplied; its construction from GGH is a new interface.
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
- [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Audited continuation conditional on uniform H1 in native periodic context; not the all-dimensional critical continuation target.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean) — Periodic smooth-data/H¹ local classical existence, not all-dimensional critical-data openness.
  - [`MethbokeAddon.WeakFouriermanB.local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L24-L28)
  - [`MethbokeAddon.WeakFouriermanB.uniform_H1_local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L46-L49)
- [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) — Exact overlap uniqueness in periodic native initial-front class.
  - [`MethbokeAddon.WeakFouriermanB.initial_front_restrict`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29-L32)
  - [`MethbokeAddon.WeakFouriermanB.initial_classical_front_unique`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135-L140)

**Structural references:** None.

**Remaining interface:** Native small ball, openness, uniform bounded-layer response and continuation; not a global a priori bound.

**Status:** NOT_RUN.

## M44

**M4.4 — GGH_NATIVE_HORIZON_ADAPTER**

Compatible finite-horizon gluing or matching independently established QFB tail and overlap; native safe Sobolev restart.

**Prerequisites:** M4.3.

**Scope:** Finite-horizon restriction/uniqueness and gluing, or separately matched 3D periodic QFB overlap.

1. Prove uniqueness and compatibility under restriction.
2. Glue cofinal horizons with native regularity.
3. For QFB preserve exact 3D periodic datum, cutoff, prefix and overlap.

**Sources:**

- [Q_CUT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean) — Cutoff source; does not by itself establish global tail.
  - [`QuasiFeffermanB.CUTOFF_NONNEG`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L11-L12)
  - [`QuasiFeffermanB.CUTOFF_POS`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L19-L20)
  - [`QuasiFeffermanB.SAFE_CUTOFF_GT`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L25-L26)
  - [`QuasiFeffermanB.ENERGY_SLICE_CUTOFF`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L31-L33)
- [Q_RESTART](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean) — Restart-set source; inspect exact hypotheses.
  - [`QuasiFeffermanB.Q05_GOOD_RESTART_SET`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean#L14-L25)
- [Q_TAIL](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean) — Candidate tail adapters within matching scope.
  - [`QuasiFeffermanB.CLASSICAL_TAIL_OF_POSITIVE_SMOOTH_NSE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L39-L43)
  - [`QuasiFeffermanB.HAS_SMOOTH_TAIL_OF_POSITIVE_REFERENCE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L67-L73)
  - [`QuasiFeffermanB.HAS_SMOOTH_TAIL_OF_POSITIVE_FLOW`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L79-L84)
- [Q_ROOT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean) — Observed branch-head source candidate. Historical matching root/contract receipt is separately indexed by Q_HIST_ROOT; no current transitive closure or new certification inferred.
  - [`QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean#L15-L15)
- [BOOK_QFB](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean) — Prepared extraction at Mathbook branch commit 24ba524e… . Exact declaration requires QFBLHExistence, QFBStrictTail, QFBSafeCutoffBridge. Historical audited upstream is Q_HIST_ROOT; do not treat extraction as independent evidence.
  - [`QuasiFeffermanB.QFB_FROM_LOCKED_ENDPOINTS`](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean#L259-L263)
- [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Conditional H1 continuation; not a universal critical bound.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [Q_HIST_ROOT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean) — Historically audited exact root. Preserve the physical LH trajectory, original weak gradient, and fixed datum cutoff. Prefix and overlap must be supplied separately.
  - [`QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean#L15-L15)
- [Q_HIST_CONTRACT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean) — Definition-level contract at audited root source. No claim these are separately designated proofs.
  - [`QuasiFeffermanB.QuasiFeffermanBStatement`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L52-L52)
  - [`QuasiFeffermanB.HasSmoothTail`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L31-L31)
  - [`QuasiFeffermanB.UniqueFuture`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L42-L43)
- [Q_HIST_SEM](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean) — Periodic 3D mean-zero solenoidal physical L2 semantics; safeCutoff=2 cutoff=||a||_2^4/(4*pi^2*nu^5).
  - [`QuasiFeffermanB.EnergySigmaZero`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L19-L19)
  - [`QuasiFeffermanB.cutoff`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L42-L42)
  - [`QuasiFeffermanB.safeCutoff`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L45-L45)
- [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Audited continuation conditional on uniform H1 in native periodic context; not the all-dimensional critical continuation target.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) — Exact overlap uniqueness in periodic native initial-front class.
  - [`MethbokeAddon.WeakFouriermanB.initial_front_restrict`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29-L32)
  - [`MethbokeAddon.WeakFouriermanB.initial_classical_front_unique`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135-L140)
- [MB_WFB_GLUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean) — Existing periodic gluing source explicitly requires the matching Leray–Hopf path and lifetime past cutoff; cannot supply the regular prefix.
  - [`MethbokeAddon.WeakFouriermanB.maximal_front_tail_overlap_of_same_leray_hopf`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L33-L41)
  - [`MethbokeAddon.WeakFouriermanB.maximal_front_tail_gluing_of_leray_hopf`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L66-L80)

**Structural references:** None.

**Remaining interface:** Compatible horizons with exact trace; QFB tail optional and limited to matched 3D periodic scope.

**Status:** NOT_RUN.

## M45

**M4.5 — GGH_SMOOTH_CORE_CALIBRATION**

Construct dense smooth initial and reference-path cores in their compatible Hilbert spaces, preserving the solenoidal constraint and the trace. Smooth references need not solve NSE.

**Prerequisites:** M4.1.

**Scope:** Density of actual smooth solenoidal data and reference paths via the Stokes-coordinate isometry.

1. Approximate weighted datum by real solenoidal smooth Fourier truncations.
2. Approximate forcing in Bochner norm by smooth time/spatial projected functions.
3. Transport dense coordinate pairs through Stokes inverse; prove smooth reference and trace compatibility.

**Sources:**

- [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Native periodic Fourier foundation; weights, solenoidality and graph completion remain.
  - [`UnitAddTorus.span_mFourier_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L134-L135)
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
- [ML_LP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean) — Lp foundation and continuity/completeness interfaces.
  - [`MeasureTheory.Lp.norm_toLp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L241-L241)
  - [`MeasureTheory.Lp.eq_zero_iff_ae_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L304-L304)
  - [`MeasureTheory.MemLp.continuousLinearMap_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L677-L680)
- [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) — Bochner integral foundation.
  - [`MeasureTheory.integral_add`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L237-L238)
  - [`MeasureTheory.integral_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L261-L262)
  - [`MeasureTheory.integral_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L275-L276)
  - [`MeasureTheory.integral_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L246-L247)
  - [`MeasureTheory.norm_integral_le_integral_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L934-L934)
- [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean) — Abstract heat/zero-trace split; native Fourier/Bochner realization remains open.
  - [`AttackOnStokes.criticalHeat_zeroTrace_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L42-L43)
  - [`AttackOnStokes.criticalHeat_normSq_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L54-L56)
  - [`AttackOnStokes.criticalDuhamelGraph_add`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L84-L87)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean) — R3 sharp Fourier cutoff smooth-representative source.
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.sharpCutoffRepresentative_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L170-L172)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.contDiff_sharpCutoffRepresentative`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L184-L185)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.norm_sharpCutoffRepresentative_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L214-L215)
- [MB_R3_DATUM](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean) — R3 datum/solenoidality source.
  - [`MethbokeAddon.R3Ehrenfest.DatumAdmission.smoothDatum_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean#L64-L65)
  - [`MethbokeAddon.R3Ehrenfest.DatumAdmission.smoothDatumToPhysicalH2Sigma_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean#L125-L128)
- [MB_HIST_HEAT_TRAJ](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean) — Audited free-heat strong measurability and positive-time H2 norm bound.
  - [`MethbokeAddon.QuasiFeffermanA.HeatTrajectory.heatTrajectory_stronglyMeasurable`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean#L125-L126)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTrajectory.heatTrajectory_norm_sq_le`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean#L156-L159)
- [ML_FOURIER_TORUS_EXT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Actual torus Fourier density, orthonormality and scalar Parseval. Vector, solenoidal and weighted Sobolev realizations remain.
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
  - [`UnitAddTorus.hasSum_sq_mFourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L301-L302)
- [ML_FOURIER_RN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean) — Actual complex Hilbert-valued Euclidean L² Fourier isometry; real conjugacy and divergence-free weighted subspaces need adapters.
  - [`MeasureTheory.Lp.fourierTransformₗᵢ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L50-L50)
  - [`MeasureTheory.Lp.norm_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89-L89)
  - [`MeasureTheory.Lp.inner_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L93-L93)
- [ML_LP_COMPLETE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean) — CompleteSpace of Lp under complete value space and 1 ≤ p. This is completion infrastructure, not a Stokes graph trace theorem.
  - [`MeasureTheory.Lp.instCompleteSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean#L378-L378)
- [MB_R3_APPROX](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean) — Physical L²/H¹ sharp Fourier cutoff convergence; weighted graph and forcing/time smooth density require more than this source.
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendsto_sharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L106-L107)
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendsto_physicalH1SharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L125-L126)
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendstoUniformlyOn_physicalH1SharpCutoff_trajectory`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L173-L176)
- [MB_R3_CUTOFF](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean) — 3D bounded real-even spectral truncation; weighted and solenoidal preservation must be transported.
  - [`MethbokeAddon.R3Ehrenfest.SharpCutoff.sharpCutoff_fourier_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean#L80-L83)
  - [`MethbokeAddon.R3Ehrenfest.SharpCutoff.norm_sharpCutoff_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean#L95-L96)
- [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean) — 3D physical L² solenoidality and Fourier-transverse characterization. Not a complete all-dimensional Sobolev projection theorem.
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.solenoidal_iff_fourier_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L271-L273)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_eq_self_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L281-L282)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_range_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L287-L288)

**Structural references:** None.

**Remaining interface:** Dense smooth solenoidal initial and reference-path cores in graph norm.

**Status:** NOT_RUN.

## M31

**M3.1 — GGH_EXACT_GRAPH_REGULARITY**

Derive an exact ordinary NSE graph hit at the representative readout, then apply native strong readout with trace.

**Prerequisites:** M4.2, M4.3, M4.5.

**Scope:** Identify the exact abstract graph hit with a strong ordinary NSE solution at the same trace.

1. Extract exact quadratic graph equality F(u)=Ea.
2. Apply Stokes coordinates to obtain projected PDE and trace; recover pressure.
3. Use native critical-to-strong lifting and smooth-data compatibility.

**Sources:**

- [L_RESPONSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean) — Abstract strict-response graph hit.
  - [`AttackOnStokes.criticalResponse_fixedPoint`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L15-L19)
  - [`AttackOnStokes.criticalResponse_targetHit`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L93-L95)
- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) — Physical periodic trace; transfer to exact GGH graph requires calibration.
  - [`QuasiFeffermanB.ENERGY_PHYSICAL_STRONG_INITIAL_TRACE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L38-L44)
  - [`QuasiFeffermanB.energyPhysicalVelocityL2_initial`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L14-L16)
- [Q_ADMIT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean) — Admission theorem; exact spectral/caloric premises must be supplied.
  - [`QuasiFeffermanB.EXACT_H1_ADMISSION_OF_SPECTRAL_CALORIC_BUDGET`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean#L18-L29)
- [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Audited physical equation/trace once a compatible LocalSobolevFlow is supplied; its construction from GGH is a new interface.
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
- [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean) — Periodic smooth-data/H¹ local classical existence, not all-dimensional critical-data openness.
  - [`MethbokeAddon.WeakFouriermanB.local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L24-L28)
  - [`MethbokeAddon.WeakFouriermanB.uniform_H1_local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L46-L49)

**Structural references:** None.

**Remaining interface:** Exact ordinary NSE graph/trace/strong regularity calibration.

**Status:** NOT_RUN.

## M32

**M3.2 — GGH_REGULARITY_HORIZON_COMPATIBILITY**

Use uniqueness and compatible restrictions to all finite horizons or an independently certified QFB tail to give global regularity at that exact datum.

**Prerequisites:** M3.1, M4.4.

**Scope:** Coherent horizons or an independently certified tail at that exact datum.

1. Compare restrictions by native uniqueness.
2. Glue cofinal finite horizons at the same datum.
3. Alternatively match independently certified periodic 3D QFB tail and overlap at fixed cutoff.

**Sources:**

- [Q_CUT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean) — Cutoff source; does not by itself establish global tail.
  - [`QuasiFeffermanB.CUTOFF_NONNEG`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L11-L12)
  - [`QuasiFeffermanB.CUTOFF_POS`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L19-L20)
  - [`QuasiFeffermanB.SAFE_CUTOFF_GT`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L25-L26)
  - [`QuasiFeffermanB.ENERGY_SLICE_CUTOFF`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L31-L33)
- [Q_RESTART](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean) — Restart-set source; inspect exact hypotheses.
  - [`QuasiFeffermanB.Q05_GOOD_RESTART_SET`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean#L14-L25)
- [Q_TAIL](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean) — Candidate tail adapters within matching scope.
  - [`QuasiFeffermanB.CLASSICAL_TAIL_OF_POSITIVE_SMOOTH_NSE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L39-L43)
  - [`QuasiFeffermanB.HAS_SMOOTH_TAIL_OF_POSITIVE_REFERENCE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L67-L73)
  - [`QuasiFeffermanB.HAS_SMOOTH_TAIL_OF_POSITIVE_FLOW`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L79-L84)
- [Q_ROOT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean) — Observed branch-head source candidate. Historical matching root/contract receipt is separately indexed by Q_HIST_ROOT; no current transitive closure or new certification inferred.
  - [`QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean#L15-L15)
- [BOOK_QFB](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean) — Prepared extraction at Mathbook branch commit 24ba524e… . Exact declaration requires QFBLHExistence, QFBStrictTail, QFBSafeCutoffBridge. Historical audited upstream is Q_HIST_ROOT; do not treat extraction as independent evidence.
  - [`QuasiFeffermanB.QFB_FROM_LOCKED_ENDPOINTS`](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean#L259-L263)
- [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Conditional H1 continuation; not a universal critical bound.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [Q_HIST_ROOT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean) — Historically audited exact root. Preserve the physical LH trajectory, original weak gradient, and fixed datum cutoff. Prefix and overlap must be supplied separately.
  - [`QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean#L15-L15)
- [Q_HIST_CONTRACT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean) — Definition-level contract at audited root source. No claim these are separately designated proofs.
  - [`QuasiFeffermanB.QuasiFeffermanBStatement`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L52-L52)
  - [`QuasiFeffermanB.HasSmoothTail`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L31-L31)
  - [`QuasiFeffermanB.UniqueFuture`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L42-L43)
- [Q_HIST_SEM](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean) — Periodic 3D mean-zero solenoidal physical L2 semantics; safeCutoff=2 cutoff=||a||_2^4/(4*pi^2*nu^5).
  - [`QuasiFeffermanB.EnergySigmaZero`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L19-L19)
  - [`QuasiFeffermanB.cutoff`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L42-L42)
  - [`QuasiFeffermanB.safeCutoff`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L45-L45)
- [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Audited continuation conditional on uniform H1 in native periodic context; not the all-dimensional critical continuation target.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) — Exact overlap uniqueness in periodic native initial-front class.
  - [`MethbokeAddon.WeakFouriermanB.initial_front_restrict`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29-L32)
  - [`MethbokeAddon.WeakFouriermanB.initial_classical_front_unique`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135-L140)
- [MB_WFB_GLUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean) — Existing periodic gluing source explicitly requires the matching Leray–Hopf path and lifetime past cutoff; cannot supply the regular prefix.
  - [`MethbokeAddon.WeakFouriermanB.maximal_front_tail_overlap_of_same_leray_hopf`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L33-L41)
  - [`MethbokeAddon.WeakFouriermanB.maximal_front_tail_gluing_of_leray_hopf`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L66-L80)

**Structural references:** None.

**Remaining interface:** Finite-horizon uniqueness/gluing; optional QFB tail only in independently matched scope.

**Status:** NOT_RUN.

## M11

**M1.1 — GGH_SMOOTH_READOUT_RESTRICTION**

Restrict witnesses to smooth readouts, with actual regularity and matching trace.

**Prerequisites:** M3.1, M4.5.

**Scope:** Restrict witnesses to native smooth readouts.

1. Restrict W to smooth trace; retain actual graph witness.
2. Apply native soundness at the identical trace.
3. Construct witnesses for already admitted smooth data using response completeness.

**Sources:**

- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)
- [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) — Physical periodic trace; transfer to exact GGH graph requires calibration.
  - [`QuasiFeffermanB.ENERGY_PHYSICAL_STRONG_INITIAL_TRACE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L38-L44)
  - [`QuasiFeffermanB.energyPhysicalVelocityL2_initial`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L14-L16)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [MB_R3_DATUM](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean) — R3 datum/solenoidality source.
  - [`MethbokeAddon.R3Ehrenfest.DatumAdmission.smoothDatum_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean#L64-L65)
  - [`MethbokeAddon.R3Ehrenfest.DatumAdmission.smoothDatumToPhysicalH2Sigma_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean#L125-L128)
- [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Audited physical equation/trace once a compatible LocalSobolevFlow is supplied; its construction from GGH is a new interface.
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
- [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean) — Periodic smooth-data/H¹ local classical existence, not all-dimensional critical-data openness.
  - [`MethbokeAddon.WeakFouriermanB.local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L24-L28)
  - [`MethbokeAddon.WeakFouriermanB.uniform_H1_local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L46-L49)

**Structural references:** None.

**Remaining interface:** Identify native smooth trace with exact GGH graph readout on the admitted domain.

**Status:** NOT_RUN.

## M12

**M1.2 — GGH_QUOTIENT_RETRACTION_SURJECTION**

Compose inverse bijective quotient readout with total regularity retraction, using a regular seed.

**Prerequisites:** M1.1.

**Scope:** Prove quotient bijection in this bridge using L_REP, then compose its inverse with the total seed retraction. No M2 premise required.

1. Quotient by equal trace; prove induced readout bijective.
2. Choose zero regular seed and define retraction P.
3. Compose inverse readout with P; prove onto, not universal fidelity.

**Sources:**

- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)
- [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean) — Abstract retraction, collision and equivalence; no universal coverage.
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L24-L26)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L35-L36)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_IDEMPOTENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L41-L42)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L51-L52)
  - [`AttackOnStokes.GGH_RETRACTION_ID_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L64-L65)
  - [`AttackOnStokes.GGH_RETRACTION_COLLISION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L74-L76)
  - [`AttackOnStokes.GGH_RETRACTION_REPRESENTATIVE_LIFT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L84-L87)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_SMOOTH_ADMISSION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L94-L98)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_CLOSED`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L117-L120)
  - [`AttackOnStokes.GGH_RETRACTION_CONTINUITY_IFF_INJECTIVITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L131-L135)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)

**Structural references:** None.

**Remaining interface:** Transport quotient bijection and choose a regular seed; exact fidelity only on admitted data.

**Status:** NOT_RUN.

## M21

**M2.1 — GGH_SMOOTH_QUOTIENT_READOUT**

Define the reverse smooth-data readout and prove its image is D_T^infty, with uniqueness at quotient level.

**Prerequisites:** M1.2, M3.1.

**Scope:** Expose the reverse quotient readout and image equality; do not identify the raw witness readout with a bijection.

1. Descend trace by quotient elimination.
2. Use soundness and completeness to identify image D.
3. Prove injectivity by definition of equivalence.

**Sources:**

- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)
- [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) — Physical periodic trace; transfer to exact GGH graph requires calibration.
  - [`QuasiFeffermanB.ENERGY_PHYSICAL_STRONG_INITIAL_TRACE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L38-L44)
  - [`QuasiFeffermanB.energyPhysicalVelocityL2_initial`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L14-L16)
- [MB_R3_DATUM](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean) — R3 datum/solenoidality source.
  - [`MethbokeAddon.R3Ehrenfest.DatumAdmission.smoothDatum_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean#L64-L65)
  - [`MethbokeAddon.R3Ehrenfest.DatumAdmission.smoothDatumToPhysicalH2Sigma_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean#L125-L128)
- [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Audited physical equation/trace once a compatible LocalSobolevFlow is supplied; its construction from GGH is a new interface.
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)

**Structural references:** None.

**Remaining interface:** Native smooth quotient readout and image equality.

**Status:** NOT_RUN.

## M22

**M2.2 — GGH_EXACT_ADMITTED_READOUT**

Prove pi_bar o Gamma_T=P_T and equality with the input iff exact admitted data.

**Prerequisites:** M2.1.

**Scope:** Composition equals the specified retraction, with exact admitted-data fidelity.

1. Unfold Gamma as inverse readout composed with P.
2. Cancel inverse on admitted subtype.
3. Use P(a) in D to prove fixed-point iff admission.

**Sources:**

- [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean) — Abstract retraction, collision and equivalence; no universal coverage.
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L24-L26)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L35-L36)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_IDEMPOTENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L41-L42)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L51-L52)
  - [`AttackOnStokes.GGH_RETRACTION_ID_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L64-L65)
  - [`AttackOnStokes.GGH_RETRACTION_COLLISION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L74-L76)
  - [`AttackOnStokes.GGH_RETRACTION_REPRESENTATIVE_LIFT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L84-L87)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_SMOOTH_ADMISSION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L94-L98)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_CLOSED`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L117-L120)
  - [`AttackOnStokes.GGH_RETRACTION_CONTINUITY_IFF_INJECTIVITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L131-L135)
- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)

**Structural references:** None.

**Remaining interface:** Prove the composition equals the retraction, not identity on all S.

**Status:** NOT_RUN.

## M23

**M2.3 — GGH_ADMITTED_INJECTIVITY**

Gamma_T restricted to D_T^infty is a bijection. Full ambient injectivity iff full exact coverage.

**Prerequisites:** M2.2.

**Scope:** Admitted restriction is bijective; ambient injectivity remains equivalent to universal coverage.

1. Restrict Gamma to D and use readout as inverse.
2. Compare Gamma(a) and Gamma(P(a)) under ambient injectivity.
3. Conversely use full admission to obtain left inverse on S.

**Sources:**

- [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean) — Abstract retraction, collision and equivalence; no universal coverage.
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L24-L26)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L35-L36)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_IDEMPOTENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L41-L42)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L51-L52)
  - [`AttackOnStokes.GGH_RETRACTION_ID_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L64-L65)
  - [`AttackOnStokes.GGH_RETRACTION_COLLISION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L74-L76)
  - [`AttackOnStokes.GGH_RETRACTION_REPRESENTATIVE_LIFT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L84-L87)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_SMOOTH_ADMISSION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L94-L98)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_CLOSED`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L117-L120)
  - [`AttackOnStokes.GGH_RETRACTION_CONTINUITY_IFF_INJECTIVITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L131-L135)
- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)

**Structural references:** None.

**Remaining interface:** Restrict to admitted domain; ambient injectivity remains equivalent to coverage.

**Status:** NOT_RUN.

## M51

**M5.1 — GGH_SMOOTH_SOLENOIDAL_FRECHET_LIE**

Prove completeness of the smooth Sobolev projective limit and continuity/Jacobi/solenoidality/mean-zero preservation of the vector-field bracket.

**Prerequisites:** Independent core / external adapter.

**Scope:** Smooth solenoidal Lie algebra and projective-limit topology; independent of global NSE admission. Exact native core compatibility still required.

1. Construct complete countable Sobolev projective limit.
2. Bound bracket seminorms using higher Sobolev levels.
3. Prove Jacobi, divergence preservation and periodic zero mean by differentiation/integration by parts.

**Sources:**

- [ML_LIE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean) — Vector-field bracket algebra and smoothness; divergence-free periodic adapter pending.
  - [`VectorField.lieBracket_swap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L91-L91)
  - [`VectorField.lieBracket_add_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L175-L177)
  - [`VectorField.leibniz_identity_lieBracket`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L460-L463)
  - [`ContDiff.lieBracket_vectorField`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L290-L292)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Native periodic Fourier foundation; weights, solenoidality and graph completion remain.
  - [`UnitAddTorus.span_mFourier_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L134-L135)
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
- [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean) — 3D physical L² solenoidality and Fourier-transverse characterization. Not a complete all-dimensional Sobolev projection theorem.
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.solenoidal_iff_fourier_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L271-L273)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_eq_self_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L281-L282)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_range_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L287-L288)

**Structural references:** None.

**Remaining interface:** Prove projective-limit completeness, continuity, Jacobi, divergence-free and zero-mean preservation.

**Status:** NOT_RUN.

## M52

**M5.2 — GGH_NATIVE_SMOOTH_ATLAS_RESPONSE**

Compatible smooth-data solution maps and continuous tangent lifts on all safe Sobolev levels; prove trace inverse and Frechet smoothness.

**Prerequisites:** M4.2, M4.3, M2.1, M5.1.

**Scope:** Construct safe-Sobolev solution charts, differentiability, and tangent trace inverse.

1. Differentiate implicit graph equation to obtain J=R_u E.
2. Establish compatible charts at each safe Sobolev level and uniqueness on overlaps.
3. Prove Frechet differentiability and trace left inverse; extend J on critical Hilbert space.

**Sources:**

- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Finite causal inverse, not a native Stokes proof.
  - [`AttackOnStokes.GGH_FINITE_CELL_INVERSE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L548-L553)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L625-L631)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L642-L648)
  - [`AttackOnStokes.GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L811-L813)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L866-L871)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [MB_DUHAMEL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean) — H1/L2 native candidate; critical all-dimensional graph adapter pending.
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_norm_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L96-L97)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_zero_trace`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L102-L104)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_toLp_apply`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L110-L113)
- [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) — Physical periodic trace; transfer to exact GGH graph requires calibration.
  - [`QuasiFeffermanB.ENERGY_PHYSICAL_STRONG_INITIAL_TRACE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L38-L44)
  - [`QuasiFeffermanB.energyPhysicalVelocityL2_initial`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L14-L16)
- [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Audited physical equation/trace once a compatible LocalSobolevFlow is supplied; its construction from GGH is a new interface.
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
- [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean) — Periodic smooth-data/H¹ local classical existence, not all-dimensional critical-data openness.
  - [`MethbokeAddon.WeakFouriermanB.local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L24-L28)
  - [`MethbokeAddon.WeakFouriermanB.uniform_H1_local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L46-L49)
- [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) — Exact overlap uniqueness in periodic native initial-front class.
  - [`MethbokeAddon.WeakFouriermanB.initial_front_restrict`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29-L32)
  - [`MethbokeAddon.WeakFouriermanB.initial_classical_front_unique`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135-L140)

**Structural references:** None.

**Remaining interface:** Compatible safe-Sobolev chart differentiability and trace inverse.

**Status:** NOT_RUN.

## M53

**M5.3 — GGH_TRANSPORTED_TANGENT_LIE_METRIC**

Transport Lie bracket, Jacobi, adjoint representation and weak metric through the tangent isomorphism.

**Prerequisites:** M5.1, M5.2.

**Scope:** Transport the smooth bracket and weak metric through the actual tangent isomorphism.

1. Transport bracket using trace inverse.
2. Transport Jacobi, continuity and Lie adjoint representation.
3. Pull back graph inner product and prove positive weak metric.

**Sources:**

- [ML_LIE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean) — Vector-field bracket algebra and smoothness; divergence-free periodic adapter pending.
  - [`VectorField.lieBracket_swap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L91-L91)
  - [`VectorField.lieBracket_add_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L175-L177)
  - [`VectorField.leibniz_identity_lieBracket`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L460-L463)
  - [`ContDiff.lieBracket_vectorField`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean#L290-L292)
- [ML_ADJOINT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean) — Adjoints and linear isometry foundation.
  - [`ContinuousLinearMap.adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L114-L114)
  - [`ContinuousLinearMap.adjoint_inner_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L123-L123)
  - [`ContinuousLinearMap.adjoint_inner_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L127-L127)
  - [`ContinuousLinearMap.adjoint_adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L132-L132)
  - [`ContinuousLinearMap.adjoint_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L138-L138)
  - [`InnerProductSpace.isStarProjection_rankOne_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L482-L483)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)

**Structural references:** HV_GRAM.

**Remaining interface:** Transport bracket and metric through exact tangent isomorphism; not full Hilbert Lie algebra.

**Status:** NOT_RUN.

## M61

**M6.1 — GGH_SMOOTH_REFERENCE_HILBERT_DENSITY**

Use the actual dense smooth initial/forcing cores and Stokes graph isometry to give closure_X(X_T^infty)=X_T. Heat-core density is closure_X(E(S))=E(H_c), not all of X_T.

**Prerequisites:** M4.1, M4.5.

**Scope:** Dense smooth reference core in X_T and separate dense heat core in E(H_c).

1. Use dense smooth datum and forcing coordinate pairs.
2. Transport through Stokes isometry to obtain full reference density.
3. Identify closed zero-forcing heat range and its separate dense smooth core.

**Sources:**

- [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Native periodic Fourier foundation; weights, solenoidality and graph completion remain.
  - [`UnitAddTorus.span_mFourier_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L134-L135)
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
- [ML_L2](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean) — Hilbert L2 module.
  - [`MeasureTheory.memLp_two_iff_integrable_sq_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L45-L46)
  - [`MeasureTheory.L2.inner_def`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L137-L137)
  - [`MeasureTheory.L2.innerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L190-L190)
  - [`MeasureTheory.L2.integrable_inner`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L172-L172)
- [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) — Bochner integral foundation.
  - [`MeasureTheory.integral_add`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L237-L238)
  - [`MeasureTheory.integral_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L261-L262)
  - [`MeasureTheory.integral_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L275-L276)
  - [`MeasureTheory.integral_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L246-L247)
  - [`MeasureTheory.norm_integral_le_integral_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L934-L934)
- [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean) — Abstract heat/zero-trace split; native Fourier/Bochner realization remains open.
  - [`AttackOnStokes.criticalHeat_zeroTrace_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L42-L43)
  - [`AttackOnStokes.criticalHeat_normSq_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L54-L56)
  - [`AttackOnStokes.criticalDuhamelGraph_add`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L84-L87)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean) — R3 sharp Fourier cutoff smooth-representative source.
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.sharpCutoffRepresentative_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L170-L172)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.contDiff_sharpCutoffRepresentative`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L184-L185)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.norm_sharpCutoffRepresentative_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L214-L215)
- [ML_FOURIER_TORUS_EXT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Actual torus Fourier density, orthonormality and scalar Parseval. Vector, solenoidal and weighted Sobolev realizations remain.
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
  - [`UnitAddTorus.hasSum_sq_mFourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L301-L302)
- [ML_FOURIER_RN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean) — Actual complex Hilbert-valued Euclidean L² Fourier isometry; real conjugacy and divergence-free weighted subspaces need adapters.
  - [`MeasureTheory.Lp.fourierTransformₗᵢ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L50-L50)
  - [`MeasureTheory.Lp.norm_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89-L89)
  - [`MeasureTheory.Lp.inner_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L93-L93)
- [MB_R3_APPROX](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean) — Physical L²/H¹ sharp Fourier cutoff convergence; weighted graph and forcing/time smooth density require more than this source.
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendsto_sharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L106-L107)
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendsto_physicalH1SharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L125-L126)
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendstoUniformlyOn_physicalH1SharpCutoff_trajectory`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L173-L176)

**Structural references:** None.

**Remaining interface:** Transport actual smooth initial/forcing density by the native Stokes isometry.

**Status:** NOT_RUN.

## M62

**M6.2 — GGH_LOCAL_TANGENT_HILBERT_DENSITY**

Since trace J_a=Id, ||h||_Hc<=||trace|| ||J_a h||_X. Completeness gives closed J_a(H_c); continuity of J_a and density S in H_c give closure_X J_a(S)=J_a(H_c).

**Prerequisites:** M4.5, M5.2.

**Scope:** Bounded-below tangent lift using trace and completeness, then relative density.

1. Use trace left inverse to bound J below.
2. Lift convergent range sequences to Cauchy sequences in complete H_c.
3. Approximate h by smooth h_j and apply continuity of J.

**Sources:**

- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [ML_L2](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean) — Hilbert L2 module.
  - [`MeasureTheory.memLp_two_iff_integrable_sq_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L45-L46)
  - [`MeasureTheory.L2.inner_def`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L137-L137)
  - [`MeasureTheory.L2.innerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L190-L190)
  - [`MeasureTheory.L2.integrable_inner`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L172-L172)
- [ML_ADJOINT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean) — Adjoints and linear isometry foundation.
  - [`ContinuousLinearMap.adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L114-L114)
  - [`ContinuousLinearMap.adjoint_inner_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L123-L123)
  - [`ContinuousLinearMap.adjoint_inner_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L127-L127)
  - [`ContinuousLinearMap.adjoint_adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L132-L132)
  - [`ContinuousLinearMap.adjoint_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L138-L138)
  - [`InnerProductSpace.isStarProjection_rankOne_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L482-L483)
- [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) — Physical periodic trace; transfer to exact GGH graph requires calibration.
  - [`QuasiFeffermanB.ENERGY_PHYSICAL_STRONG_INITIAL_TRACE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L38-L44)
  - [`QuasiFeffermanB.energyPhysicalVelocityL2_initial`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L14-L16)
- [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean) — R3 sharp Fourier cutoff smooth-representative source.
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.sharpCutoffRepresentative_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L170-L172)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.contDiff_sharpCutoffRepresentative`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L184-L185)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.norm_sharpCutoffRepresentative_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L214-L215)
- [ML_LP_COMPLETE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean) — CompleteSpace of Lp under complete value space and 1 ≤ p. This is completion infrastructure, not a Stokes graph trace theorem.
  - [`MeasureTheory.Lp.instCompleteSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean#L378-L378)

**Structural references:** None.

**Remaining interface:** Bounded-below tangent lift using trace and completeness.

**Status:** NOT_RUN.

## M63

**M6.3 — GGH_ADMITTED_SMOOTH_DATA_DENSITY**

For a in open critical admitted D_T^c, choose smooth a_j->a in H_c. Eventually a_j are in D_T^c intersect S. The local continuous solution map gives u_(a_j)->u_a in X_T. This is relative admitted-domain density, not density in the whole ambient space.

**Prerequisites:** M4.3, M4.5, M3.1.

**Scope:** Relative admitted-domain density via openness and continuous solution map.

1. Approximate admitted datum by smooth data in H_c.
2. Use openness for eventual admission.
3. Use chart continuity and native smooth lifting for graph convergence.

**Sources:**

- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [L_ADMIT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean) — Abstract gauge majorants, not global coverage.
  - [`AttackOnStokes.criticalAdmission_of_momentBound`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L21-L24)
  - [`AttackOnStokes.criticalAdmission_ballMajorant`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L40-L42)
  - [`AttackOnStokes.criticalAdmission_lipschitzMajorant`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L49-L52)
- [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Native periodic Fourier foundation; weights, solenoidality and graph completion remain.
  - [`UnitAddTorus.span_mFourier_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L134-L135)
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean) — R3 sharp Fourier cutoff smooth-representative source.
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.sharpCutoffRepresentative_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L170-L172)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.contDiff_sharpCutoffRepresentative`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L184-L185)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.norm_sharpCutoffRepresentative_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L214-L215)
- [MB_R3_APPROX](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean) — Physical L²/H¹ sharp Fourier cutoff convergence; weighted graph and forcing/time smooth density require more than this source.
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendsto_sharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L106-L107)
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendsto_physicalH1SharpCutoff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L125-L126)
  - [`MethbokeAddon.R3Ehrenfest.Approximation.tendstoUniformlyOn_physicalH1SharpCutoff_trajectory`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean#L173-L176)
- [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean) — Periodic smooth-data/H¹ local classical existence, not all-dimensional critical-data openness.
  - [`MethbokeAddon.WeakFouriermanB.local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L24-L28)
  - [`MethbokeAddon.WeakFouriermanB.uniform_H1_local_initial_classical_front_exists`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean#L46-L49)

**Structural references:** None.

**Remaining interface:** Native openness and continuity give density relative to admitted critical data only.

**Status:** NOT_RUN.

## M64

**M6.4 — GGH_OPEN_RADIAL_COMPONENTS_COUNTABLE**

Rational logarithmic amplitudes enumerate components of an open radial section.

**Prerequisites:** Independent core / external adapter.

**Scope:** For an explicitly open radial section, enumerate components by rational anchors. Native instantiation later uses M4.3.

1. Take open preimage under exponential radial map.
2. Enumerate disjoint interval components by rational anchors.
3. Count finite endpoints, treating unbounded intervals separately.

**Sources:**

- [ML_CONNECTED](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean) — Connected component definitions and basic properties.
  - [`connectedComponentIn_subset`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L531-L531)
  - [`isPreconnected_connectedComponentIn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L538-L539)
- [ML_COUNT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean) — Countability of disjoint nonempty open intervals.
  - [`Set.PairwiseDisjoint.countable_of_Ioo`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631-L633)
- [ML_BOREL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean) — Borel foundation; endpoint-graph measurability remains to prove.
  - [`IsOpen.measurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L222-L222)
  - [`IsClosed.measurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L256-L256)
- [ML_RADIAL_INTERVAL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean) — Countability of pairwise disjoint nonempty bounded open intervals in a second-countable order topology. Handle unbounded components by rational anchors or explicit endpoint cases.
  - [`Set.PairwiseDisjoint.countable_of_Ioo`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631-L633)

**Structural references:** None.

**Remaining interface:** Rational-anchor enumeration of components of open log-amplitude sections.

**Status:** NOT_RUN.

## M65

**M6.5 — GGH_ACCESSIBLE_ENDPOINTS_BOREL**

On the open direction set for each rational anchor, left endpoints are upper semicontinuous and right endpoints lower semicontinuous; finite endpoint graphs are Borel.

**Prerequisites:** M6.4.

**Scope:** Prove Borel endpoint graphs on each open anchor domain via upper/lower semicontinuity and finite-endpoint restriction.

1. Define open anchor domains and extended-real endpoints.
2. Use persistence of compact radial segments to prove endpoint semicontinuity.
3. Restrict to finite endpoints and take countable union of Borel graphs.

**Sources:**

- [ML_COUNT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean) — Countability of disjoint nonempty open intervals.
  - [`Set.PairwiseDisjoint.countable_of_Ioo`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631-L633)
- [ML_BOREL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean) — Borel foundation; endpoint-graph measurability remains to prove.
  - [`IsOpen.measurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L222-L222)
  - [`IsClosed.measurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L256-L256)
- [ML_POLISH](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean) — Borel image/Polish-space foundation.
  - [`MeasurableSet.image_of_measurable_injOn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L834-L838)
  - [`Continuous.measurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L853-L856)
  - [`Measurable.measurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L881-L884)
- [ML_CONNECTED](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean) — Connected component definitions and basic properties.
  - [`connectedComponentIn_subset`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L531-L531)
  - [`isPreconnected_connectedComponentIn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L538-L539)
- [ML_RADIAL_INTERVAL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean) — Countability of pairwise disjoint nonempty bounded open intervals in a second-countable order topology. Handle unbounded components by rational anchors or explicit endpoint cases.
  - [`Set.PairwiseDisjoint.countable_of_Ioo`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631-L633)
- [ML_SEMICONT_BOREL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean) — Measurability of semicontinuous endpoint maps in appropriate ordered Borel codomains. Prove endpoint semicontinuity and handle finite/infinite values and anchor subdomains.
  - [`UpperSemicontinuous.measurable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L648-L649)
  - [`LowerSemicontinuous.measurable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L685-L686)

**Structural references:** None.

**Remaining interface:** Prove upper/lower semicontinuity of interval endpoints and Borel finite graphs.

**Status:** NOT_RUN.

## M66

**M6.6 — GGH_FINITE_SECTION_NULL_FRONTIER**

Polar integration in every finite-dimensional linear section yields nullity from countable radial sections.

**Prerequisites:** M6.5.

**Scope:** Use product-null sections in finite coordinate charts and Lipschitz preservation of d-dimensional nullity. Polar integration remains an alternative.

1. Use signed coordinate charts on nonzero finite-dimensional section.
2. Apply Fubini to Borel sets with countable radial fibres.
3. Exhaust by bounded boxes; use Lipschitz Hausdorff nullity and orthonormal volume identification.

**Sources:**

- [ML_PRODUCT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean) — Product-null/Fubini candidate; fully qualified namespace must be checked before imports.
  - [`MeasureTheory.Measure.measure_prod_null_of_ae_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L384-L385)
  - [`MeasureTheory.Measure.measure_prod_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L399-L400)
- [ML_HAAR](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean) — Finite-dimensional volume foundation; exact polar formula or coordinate chart route not locked.
  - [`MeasureTheory.addHaarMeasure_eq_volume_pi`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L117-L118)
  - [`MeasureTheory.Measure.addHaar_submodule`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L172-L174)
  - [`MeasureTheory.Measure.addHaar_image_continuousLinearEquiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L317-L318)
- [ML_POLISH](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean) — Borel image/Polish-space foundation.
  - [`MeasurableSet.image_of_measurable_injOn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L834-L838)
  - [`Continuous.measurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L853-L856)
  - [`Measurable.measurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L881-L884)
- [ML_COUNT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean) — Countability of disjoint nonempty open intervals.
  - [`Set.PairwiseDisjoint.countable_of_Ioo`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631-L633)
- [ML_NULL_COUNTABLE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Typeclasses/NullSingletonClass.lean) — Countable radial endpoint sections have measure zero in real Lebesgue measure after identifying its NullSingletonClass.
  - [`Set.Countable.measure_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Typeclasses/NullSingletonClass.lean#L58-L59)
- [ML_PROD_NULL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean) — A measurable set with a.e. null vertical sections has product measure zero; requires measurability and the measure instances of the source theorem.
  - [`MeasureTheory.Measure.measure_prod_null_of_ae_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L384-L385)
  - [`MeasureTheory.Measure.measure_prod_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L399-L400)
- [ML_LIP_HAUSDORFF](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Hausdorff.lean) — Lipschitz image bound for Hausdorff measure plus its equality to volume on finite real coordinate spaces. Provides a chart-based route, not a proof of chart measurability or bounded-box Lipschitz constants.
  - [`LipschitzOnWith.hausdorffMeasure_image_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L724-L725)
  - [`LipschitzWith.hausdorffMeasure_image_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L736-L737)
  - [`MeasureTheory.hausdorffMeasure_pi_real`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L879-L880)
- [ML_HAAR_REPR](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean) — Transfer finite-dimensional inner-product volume to orthonormal coordinates; verify induced measure and coordinate-product identifications.
  - [`OrthonormalBasis.measurePreserving_repr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L111-L112)
  - [`OrthonormalBasis.measurePreserving_repr_symm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L114-L115)

**Structural references:** None.

**Remaining interface:** Exact polar integration or validated finite-dimensional charts; null radial sections imply null accessible frontier.

**Status:** NOT_RUN.

## M67

**M6.7 — GGH_NULL_FRONTIER_UNBOUNDED_WITNESSES**

Combine the measure theorem with M4 bounded-layer continuation: every admitted sequence tending to an accessible endpoint has unbounded graph norms tending to infinity. No Ehrenfest identity or obstruction existence is assumed.

**Prerequisites:** M6.6, M4.3.

**Scope:** At actual accessible endpoints use bounded-layer closure to exclude every bounded subsequence of regular witnesses.

1. Show accessible finite endpoint is outside open admission.
2. Extract bounded subsequence if graph norms fail to diverge.
3. Apply bounded-layer closure for contradiction; retain independent finite-section nullity.

**Sources:**

- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Finite causal inverse, not a native Stokes proof.
  - [`AttackOnStokes.GGH_FINITE_CELL_INVERSE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L548-L553)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L625-L631)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L642-L648)
  - [`AttackOnStokes.GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L811-L813)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L866-L871)
- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)
- [ML_PRODUCT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean) — Product-null/Fubini candidate; fully qualified namespace must be checked before imports.
  - [`MeasureTheory.Measure.measure_prod_null_of_ae_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L384-L385)
  - [`MeasureTheory.Measure.measure_prod_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L399-L400)
- [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Conditional H1 continuation; not a universal critical bound.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Audited continuation conditional on uniform H1 in native periodic context; not the all-dimensional critical continuation target.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) — Exact overlap uniqueness in periodic native initial-front class.
  - [`MethbokeAddon.WeakFouriermanB.initial_front_restrict`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29-L32)
  - [`MethbokeAddon.WeakFouriermanB.initial_classical_front_unique`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135-L140)

**Structural references:** None.

**Remaining interface:** Combine M6.6 with native bounded-layer closure to force graph-norm escape.

**Status:** NOT_RUN.

## DU01

**DU01 — GGH_MISSING_DATUM_FIRST_OBSTRUCTION**

Every nonadmitted nonzero target has a first finite endpoint on the ray issuing from its small-data core.

**Prerequisites:** M4.3, M6.4.

**Scope:** Use open admission and nonempty small-data ball to get first finite accessible endpoint if a nonzero datum is missing.

1. Choose small admitted amplitude below target.
2. Take component containing that amplitude.
3. Missing target bounds its first right endpoint; prove nonadmission and accessibility.

**Sources:**

- [L_ADMIT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean) — Abstract gauge majorants, not global coverage.
  - [`AttackOnStokes.criticalAdmission_of_momentBound`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L21-L24)
  - [`AttackOnStokes.criticalAdmission_ballMajorant`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L40-L42)
  - [`AttackOnStokes.criticalAdmission_lipschitzMajorant`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean#L49-L52)
- [ML_CONNECTED](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean) — Connected component definitions and basic properties.
  - [`connectedComponentIn_subset`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L531-L531)
  - [`isPreconnected_connectedComponentIn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L538-L539)
- [ML_COUNT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean) — Countability of disjoint nonempty open intervals.
  - [`Set.PairwiseDisjoint.countable_of_Ioo`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631-L633)
- [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean) — Abstract retraction, collision and equivalence; no universal coverage.
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L24-L26)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L35-L36)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_IDEMPOTENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L41-L42)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L51-L52)
  - [`AttackOnStokes.GGH_RETRACTION_ID_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L64-L65)
  - [`AttackOnStokes.GGH_RETRACTION_COLLISION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L74-L76)
  - [`AttackOnStokes.GGH_RETRACTION_REPRESENTATIVE_LIFT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L84-L87)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_SMOOTH_ADMISSION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L94-L98)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_CLOSED`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L117-L120)
  - [`AttackOnStokes.GGH_RETRACTION_CONTINUITY_IFF_INJECTIVITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L131-L135)
- [ML_RADIAL_INTERVAL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean) — Countability of pairwise disjoint nonempty bounded open intervals in a second-countable order topology. Handle unbounded components by rational anchors or explicit endpoint cases.
  - [`Set.PairwiseDisjoint.countable_of_Ioo`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean#L631-L633)

**Structural references:** QQ_GEOM.

**Remaining interface:** First accessible radial endpoint from a missing target and small-data openness.

**Status:** NOT_RUN.

## DU02

**DU02 — GGH_CONSTRUCTIVE_IFF_NOT_OBSTRUCTIVE**

Exact all-data representation iff no accessible radial endpoint iff full injectivity of the specified retraction.

**Prerequisites:** DU01, M2.3.

**Scope:** Full coverage iff no accessible endpoint iff full injectivity of specified retraction.

1. Use DU01 contrapositively for coverage from empty frontier.
2. Full coverage makes every radial preimage all real.
3. Compose with retraction injectivity equivalence.

**Sources:**

- [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean) — Abstract retraction, collision and equivalence; no universal coverage.
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L24-L26)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L35-L36)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_IDEMPOTENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L41-L42)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L51-L52)
  - [`AttackOnStokes.GGH_RETRACTION_ID_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L64-L65)
  - [`AttackOnStokes.GGH_RETRACTION_COLLISION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L74-L76)
  - [`AttackOnStokes.GGH_RETRACTION_REPRESENTATIVE_LIFT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L84-L87)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_SMOOTH_ADMISSION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L94-L98)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_CLOSED`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L117-L120)
  - [`AttackOnStokes.GGH_RETRACTION_CONTINUITY_IFF_INJECTIVITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L131-L135)
- [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Abstract witness/readout/quotient theorem supply.
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L73-L77)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_APPROX`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L87-L95)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L149-L155)
  - [`AttackOnStokes.gghRegularReadout_surjective`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L189-L193)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_QUOTIENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L210-L212)
- [ML_CONNECTED](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean) — Connected component definitions and basic properties.
  - [`connectedComponentIn_subset`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L531-L531)
  - [`isPreconnected_connectedComponentIn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean#L538-L539)

**Structural references:** None.

**Remaining interface:** Equivalence of full coverage, no endpoint and specified retraction injectivity.

**Status:** NOT_RUN.

## DU03

**DU03 — GGH_GLOBAL_BRANCH_ASSEMBLY**

All finite-horizon contexts imply compatible global strong trajectories by uniqueness, or use independently proved fixed-target QFB prefix/tail where applicable.

**Prerequisites:** M3.2.

**Scope:** Glue compatible horizons or matched fixed-target QFB prefix/tail for the admitted datum.

1. Obtain exact native witness for each available horizon.
2. Glue by uniqueness.
3. Use fixed-target QFB only with independently justified matching prefix and tail.

**Sources:**

- [Q_TAIL](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean) — Candidate tail adapters within matching scope.
  - [`QuasiFeffermanB.CLASSICAL_TAIL_OF_POSITIVE_SMOOTH_NSE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L39-L43)
  - [`QuasiFeffermanB.HAS_SMOOTH_TAIL_OF_POSITIVE_REFERENCE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L67-L73)
  - [`QuasiFeffermanB.HAS_SMOOTH_TAIL_OF_POSITIVE_FLOW`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean#L79-L84)
- [Q_CUT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean) — Cutoff source; does not by itself establish global tail.
  - [`QuasiFeffermanB.CUTOFF_NONNEG`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L11-L12)
  - [`QuasiFeffermanB.CUTOFF_POS`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L19-L20)
  - [`QuasiFeffermanB.SAFE_CUTOFF_GT`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L25-L26)
  - [`QuasiFeffermanB.ENERGY_SLICE_CUTOFF`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean#L31-L33)
- [Q_RESTART](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean) — Restart-set source; inspect exact hypotheses.
  - [`QuasiFeffermanB.Q05_GOOD_RESTART_SET`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean#L14-L25)
- [Q_ROOT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean) — Observed branch-head source candidate. Historical matching root/contract receipt is separately indexed by Q_HIST_ROOT; no current transitive closure or new certification inferred.
  - [`QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean#L15-L15)
- [BOOK_QFB](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean) — Prepared extraction at Mathbook branch commit 24ba524e… . Exact declaration requires QFBLHExistence, QFBStrictTail, QFBSafeCutoffBridge. Historical audited upstream is Q_HIST_ROOT; do not treat extraction as independent evidence.
  - [`QuasiFeffermanB.QFB_FROM_LOCKED_ENDPOINTS`](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean#L259-L263)
- [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Conditional H1 continuation; not a universal critical bound.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [Q_HIST_ROOT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean) — Historically audited exact root. Preserve the physical LH trajectory, original weak gradient, and fixed datum cutoff. Prefix and overlap must be supplied separately.
  - [`QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean#L15-L15)
- [Q_HIST_CONTRACT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean) — Definition-level contract at audited root source. No claim these are separately designated proofs.
  - [`QuasiFeffermanB.QuasiFeffermanBStatement`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L52-L52)
  - [`QuasiFeffermanB.HasSmoothTail`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L31-L31)
  - [`QuasiFeffermanB.UniqueFuture`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L42-L43)
- [Q_HIST_SEM](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean) — Periodic 3D mean-zero solenoidal physical L2 semantics; safeCutoff=2 cutoff=||a||_2^4/(4*pi^2*nu^5).
  - [`QuasiFeffermanB.EnergySigmaZero`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L19-L19)
  - [`QuasiFeffermanB.cutoff`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L42-L42)
  - [`QuasiFeffermanB.safeCutoff`](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L45-L45)
- [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Audited continuation conditional on uniform H1 in native periodic context; not the all-dimensional critical continuation target.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) — Exact overlap uniqueness in periodic native initial-front class.
  - [`MethbokeAddon.WeakFouriermanB.initial_front_restrict`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29-L32)
  - [`MethbokeAddon.WeakFouriermanB.initial_classical_front_unique`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135-L140)
- [MB_WFB_GLUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean) — Existing periodic gluing source explicitly requires the matching Leray–Hopf path and lifetime past cutoff; cannot supply the regular prefix.
  - [`MethbokeAddon.WeakFouriermanB.maximal_front_tail_overlap_of_same_leray_hopf`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L33-L41)
  - [`MethbokeAddon.WeakFouriermanB.maximal_front_tail_gluing_of_leray_hopf`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean#L66-L80)

**Structural references:** None.

**Remaining interface:** All-horizon gluing or matching independently certified tail.

**Status:** NOT_RUN.

## EH01

**EH01 — GGH_NORMALIZED_EHRENFEST_GENERATOR**

Derive normalized state equation and skew-adjoint lift, including commutator signs.

**Prerequisites:** M5.2.

**Scope:** Normalized log-amplitude evolution and skew-adjoint lift, including commutator signs.

1. Differentiate graph equation along admitted log-amplitude ray: u'=u+R_u Q(u,u).
2. Normalize psi and split G=R_u Q(u,-) into symmetric and skew parts.
3. Prove Acal=A_G+[S_G,P_psi] skew-adjoint and psi'=Acal psi.

**Sources:**

- [ML_ADJOINT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean) — Adjoints and linear isometry foundation.
  - [`ContinuousLinearMap.adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L114-L114)
  - [`ContinuousLinearMap.adjoint_inner_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L123-L123)
  - [`ContinuousLinearMap.adjoint_inner_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L127-L127)
  - [`ContinuousLinearMap.adjoint_adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L132-L132)
  - [`ContinuousLinearMap.adjoint_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L138-L138)
  - [`InnerProductSpace.isStarProjection_rankOne_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L482-L483)
- [MB_EH_ALG](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean) — Physical Ehrenfest algebra; not the GGH log-amplitude normalized state identity without adapter.
  - [`MethbokeAddon.EhrenfestObstruction.transport_multiplication_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L30-L35)
  - [`MethbokeAddon.EhrenfestObstruction.hamiltonian_multiplication_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L43-L48)
  - [`MethbokeAddon.EhrenfestObstruction.normalized_hamiltonian_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L57-L64)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [L_GP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean) — Abstract positive Gram response identities.
  - [`AttackOnStokes.packetScore_completion`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L52-L55)
  - [`AttackOnStokes.packetScore_le_normalMass`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L79-L81)
  - [`AttackOnStokes.packetScore_optimum`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L86-L88)
  - [`AttackOnStokes.normalEquation_mass`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L26-L29)

**Structural references:** HV_GRAM.

**Remaining interface:** Derive the GGH normalized log-amplitude evolution and skew-adjoint lift, including signs.

**Status:** NOT_RUN.

## EH02

**EH02 — GGH_EHRENFEST_EXPECTATION_IDENTITY**

Differentiate bounded observable expectations; commutator plus symmetrized covariance.

**Prerequisites:** EH01.

**Scope:** Differentiate expectations of bounded observables, with the symmetrized covariance and sign.

1. Differentiate expectation of fixed bounded self-adjoint W.
2. Substitute skew generator to obtain [W,Acal].
3. Expand centered covariance and check sign and identity observable.

**Sources:**

- [ML_ADJOINT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean) — Adjoints and linear isometry foundation.
  - [`ContinuousLinearMap.adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L114-L114)
  - [`ContinuousLinearMap.adjoint_inner_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L123-L123)
  - [`ContinuousLinearMap.adjoint_inner_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L127-L127)
  - [`ContinuousLinearMap.adjoint_adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L132-L132)
  - [`ContinuousLinearMap.adjoint_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L138-L138)
  - [`InnerProductSpace.isStarProjection_rankOne_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L482-L483)
- [MB_EH_ALG](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean) — Physical Ehrenfest algebra; not the GGH log-amplitude normalized state identity without adapter.
  - [`MethbokeAddon.EhrenfestObstruction.transport_multiplication_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L30-L35)
  - [`MethbokeAddon.EhrenfestObstruction.hamiltonian_multiplication_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L43-L48)
  - [`MethbokeAddon.EhrenfestObstruction.normalized_hamiltonian_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L57-L64)
- [L_GP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean) — Abstract positive Gram response identities.
  - [`AttackOnStokes.packetScore_completion`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L52-L55)
  - [`AttackOnStokes.packetScore_le_normalMass`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L79-L81)
  - [`AttackOnStokes.packetScore_optimum`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L86-L88)
  - [`AttackOnStokes.normalEquation_mass`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L26-L29)

**Structural references:** HV_GRAM, QQ_HERG.

**Remaining interface:** Differentiate bounded expectation with commutator and covariance.

**Status:** NOT_RUN.

## EH03

**EH03 — GGH_ARITHMETIC_ESCAPE_EQUIVALENCE**

Weighted graph energy and nonzero trace yield q comparable to inverse graph norm squared near a nonzero ambient endpoint.

**Prerequisites:** M4.1, M4.3, M6.7.

**Scope:** Calibrate native weighted graph-energy numerator and nonzero trace lower bound; arithmetic/prime interpretation needs its own exact adapter.

1. Define positive injective Fourier multiplier W in inhomogeneous graph coordinates.
2. Use actual energy equality and Fourier convolution bound for weighted numerator upper bound.
3. Use nonzero limiting trace for positive lower bound; divide by graph norm squared.

**Sources:**

- [Q_FOURIER](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean) — Physical periodic Fourier and critical half-order infrastructure.
  - [`QuasiFeffermanB.physicalEnergy_eq_toLp_norm_sq`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L19-L21)
  - [`QuasiFeffermanB.datumFourierCoeff_tendsto_of_L2`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L55-L62)
  - [`QuasiFeffermanB.physicalH1_cutoff_bounds`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L72-L75)
  - [`QuasiFeffermanB.physicalH1_mem_halfSobolev`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L241-L244)
- [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) — Physical periodic trace; transfer to exact GGH graph requires calibration.
  - [`QuasiFeffermanB.ENERGY_PHYSICAL_STRONG_INITIAL_TRACE`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L38-L44)
  - [`QuasiFeffermanB.energyPhysicalVelocityL2_initial`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean#L14-L16)
- [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean) — Abstract heat/zero-trace split; native Fourier/Bochner realization remains open.
  - [`AttackOnStokes.criticalHeat_zeroTrace_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L42-L43)
  - [`AttackOnStokes.criticalHeat_normSq_split`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L54-L56)
  - [`AttackOnStokes.criticalDuhamelGraph_add`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean#L84-L87)
- [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Finite causal inverse, not a native Stokes proof.
  - [`AttackOnStokes.GGH_FINITE_CELL_INVERSE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L548-L553)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L625-L631)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L642-L648)
  - [`AttackOnStokes.GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L811-L813)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L866-L871)
- [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean) — R3 sharp Fourier cutoff smooth-representative source.
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.sharpCutoffRepresentative_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L170-L172)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.contDiff_sharpCutoffRepresentative`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L184-L185)
  - [`MethbokeAddon.R3Ehrenfest.SmoothRepresentative.norm_sharpCutoffRepresentative_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean#L214-L215)
- [ML_FOURIER_TORUS_EXT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Actual torus Fourier density, orthonormality and scalar Parseval. Vector, solenoidal and weighted Sobolev realizations remain.
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
  - [`UnitAddTorus.hasSum_sq_mFourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L301-L302)
- [ML_FOURIER_RN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean) — Actual complex Hilbert-valued Euclidean L² Fourier isometry; real conjugacy and divergence-free weighted subspaces need adapters.
  - [`MeasureTheory.Lp.fourierTransformₗᵢ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L50-L50)
  - [`MeasureTheory.Lp.norm_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L89-L89)
  - [`MeasureTheory.Lp.inner_fourier_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean#L93-L93)
- [MB_R3_CUTOFF](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean) — 3D bounded real-even spectral truncation; weighted and solenoidal preservation must be transported.
  - [`MethbokeAddon.R3Ehrenfest.SharpCutoff.sharpCutoff_fourier_ae`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean#L80-L83)
  - [`MethbokeAddon.R3Ehrenfest.SharpCutoff.norm_sharpCutoff_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean#L95-L96)

**Structural references:** AH_PRIME, AH_MOMENTS, HV_GRAM.

**Remaining interface:** Weighted numerator energy upper bound and nonvanishing trace lower bound; actual prime-fibre realization if used.

**Status:** NOT_RUN.

## EH04

**EH04 — GGH_EHRENFEST_INFINITE_FLUX_OBSTRUCTION**

Use divergent Osgood primitive at each accessible endpoint, with the path oriented toward it.

**Prerequisites:** EH02, EH03.

**Scope:** Oriented divergent flux at an actual accessible endpoint, using the fixed Osgood primitive. This is necessity, not existence.

1. Fix divergent Osgood primitive before path.
2. Prove local AC chain rule, including piecewise junctions.
3. Integrate signed oriented flux toward endpoint and take q→0 limit.

**Sources:**

- [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — FTC and scalar integral identities.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)
- [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) — Bochner integral foundation.
  - [`MeasureTheory.integral_add`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L237-L238)
  - [`MeasureTheory.integral_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L261-L262)
  - [`MeasureTheory.integral_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L275-L276)
  - [`MeasureTheory.integral_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L246-L247)
  - [`MeasureTheory.norm_integral_le_integral_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L934-L934)
- [L_DECAY](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean) — Abstract scalar decay, not the native oriented Osgood flux estimate.
  - [`AttackOnStokes.scalarDecay_of_deriv_le`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L17-L20)
  - [`AttackOnStokes.exponentialSpeed_tail`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L57-L62)
  - [`AttackOnStokes.targetHit_of_exponentialBounds`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L91-L97)
- [R_DIFF](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/DIFFERENTIAL_CLOSURE.txt) — AB63/AB64 and related derived conditional research statements.

- [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean) — Scalar absolutely-continuous FTC and product law; general vector-valued weak-time derivative realization remains.
  - [`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L225-L227)
  - [`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L245-L248)
- [ML_FTC_PRIMITIVE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — Classical interval primitive under integrability and continuity hypotheses; use smooth approximation, not an unjustified everywhere derivative of L² forcing.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1140-L1142)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)

**Structural references:** MB_EH_ESCAPE, QQ_HERG.

**Remaining interface:** Divergent Osgood primitive and oriented flux at an actual accessible endpoint.

**Status:** NOT_RUN.

## EH05

**EH05 — GGH_EHRENFEST_OSGOOD_BRANCH_EQUIVALENCE**

AB63 is exactly the locally bounded ambient majorant of the negative Ehrenfest flux. Under native continuation, it is equivalent as an existence statement to full finite-horizon coverage. AB63 is only a proposition here, never a premise of the common tree.

**Prerequisites:** EH04, DU02.

**Scope:** Prove the equivalence/conditional no-escape logic for the AB63 locally bounded ambient majorant; AB63 itself remains open.

1. Define AB63 ambient locally bounded majorant away from zero.
2. Assuming it, integrate along compact amplitude segment and use bounded-layer closure to exclude first endpoint.
3. Conversely full coverage and local C¹ dependence imply local boundedness of rate; not explicit independent estimate.

**Sources:**

- [R_DIFF](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/DIFFERENTIAL_CLOSURE.txt) — AB63/AB64 and related derived conditional research statements.

- [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean) — Abstract retraction, collision and equivalence; no universal coverage.
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L24-L26)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_SURJ`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L35-L36)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_IDEMPOTENT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L41-L42)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L51-L52)
  - [`AttackOnStokes.GGH_RETRACTION_ID_IFF_CLOSURE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L64-L65)
  - [`AttackOnStokes.GGH_RETRACTION_COLLISION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L74-L76)
  - [`AttackOnStokes.GGH_RETRACTION_REPRESENTATIVE_LIFT`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L84-L87)
  - [`AttackOnStokes.GGH_INJECTIVITY_IFF_SMOOTH_ADMISSION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L94-L98)
  - [`AttackOnStokes.GGH_REGULAR_RETRACTION_CLOSED`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L117-L120)
  - [`AttackOnStokes.GGH_RETRACTION_CONTINUITY_IFF_INJECTIVITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean#L131-L135)
- [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Inverse stability and reference density conditional on supplied interfaces.
  - [`AttackOnStokes.gghSmallOperatorInverse`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L230-L235)
  - [`AttackOnStokes.GGH_REFERENCE_INVERSE_STABILITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L304-L312)
  - [`AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L372-L380)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L419-L427)
- [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — FTC and scalar integral identities.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)

**Structural references:** AH_BOUNDARY, HV_CONTRACT, QQ_GEOM.

**Remaining interface:** Exact majorant equivalence under native continuation; AB63 remains open.

**Status:** NOT_RUN.

## M91

**M9.1 — FDSN_FORCED_GRAPH_IDENTITY**

Expand the quadratic graph with zero-trace solenoidal deformation. Use the full pressure-form force for compact support, rather than infer compact support after Leray projection.

**Prerequisites:** Independent core / external adapter.

**Scope:** General-dimensional pressure-form quadratic residual algebra; zero-trace divergence-free deformation.

1. Expand full pressure-form residual for u+h.
2. Check zero trace and solenoidality.
3. Prove local support of force increment before projection.

**Sources:**

- [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Literal forced residual algebra in source scope; lift dimensions explicitly.
  - [`MethbokeAddon.FDSN.native_laplacian_add`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L45-L47)
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)
  - [`MethbokeAddon.FDSN.native_residual_momentum_on_open_slab`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L117-L129)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [FD_HIST_RESIDUAL](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Audited pressure-form residual transfer in original 3D contract. Not an all-dimensional adapter.
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)

**Structural references:** None.

**Remaining interface:** General-dimensional pressure-form quadratic residual identity with zero-trace divergence-free h.

**Status:** NOT_RUN.

## M92

**M9.2 — FDSN_ADDITIVE_ACTION_AND_FIBRES**

Prove composition, identity, inverse and free action on the unrestricted pressure-fixed velocity/force graph; transitivity on the projected graph fibres after appropriate pressure identification.

**Prerequisites:** M9.1.

**Scope:** Additive action, inverse, and graph-fibre assertions with exact pressure/force conventions.

1. Use telescoping residual differences for additive composition.
2. Prove identity, inverse and freeness via velocity.
3. Use h=v−u for unrestricted same-trace fibres; check pressure gauge.

**Sources:**

- [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Literal forced residual algebra in source scope; lift dimensions explicitly.
  - [`MethbokeAddon.FDSN.native_laplacian_add`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L45-L47)
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)
  - [`MethbokeAddon.FDSN.native_residual_momentum_on_open_slab`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L117-L129)
- [FD_FAMILY](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean) — Concrete localized family, not all-dimensional pure Rn singular lift.
  - [`MethbokeAddon.FDSN.localizedPairVelocity_compactCorrection`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L23-L28)
  - [`MethbokeAddon.FDSN.localizedPairForce_compactCorrection`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L36-L41)
  - [`MethbokeAddon.FDSN.localizedPairVelocity_terminal_blowup`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L57-L61)
  - [`MethbokeAddon.FDSN.localizedPair_exactRealization`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L107-L113)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [FD_HIST_RESIDUAL](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Audited pressure-form residual transfer in original 3D contract. Not an all-dimensional adapter.
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)

**Structural references:** None.

**Remaining interface:** Action composition, inverse and fibre transitivity on exact graph with pressure/scope fixed.

**Status:** NOT_RUN.

## M93

**M9.3 — FDSN_EXPLICIT_REGULAR_WITNESSES**

For periodic n>=2 take u=beta(t) sin(2*pi*x_2)e_1 and f=(beta'+4*pi^2*nu*beta) sin(2*pi*x_2)e_1. For R^n take a smooth compact spatial bump chi and u=beta(t)(partial_2 chi,-partial_1 chi,0,...), p=0, f=u_t-nu Delta u+(u dot grad)u. Choose beta compactly supported in positive time for zero datum and compact-time force.

**Prerequisites:** M9.1.

**Scope:** Construct explicit periodic shear and Euclidean curl-bump regular witnesses for all finite n>=2.

1. Construct periodic shear and compute force explicitly.
2. Construct Euclidean curl bump and manufactured residual.
3. Check nonzero witness, zero trace, finite energy and compact-time support.

**Sources:**

- [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Literal forced residual algebra in source scope; lift dimensions explicitly.
  - [`MethbokeAddon.FDSN.native_laplacian_add`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L45-L47)
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)
  - [`MethbokeAddon.FDSN.native_residual_momentum_on_open_slab`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L117-L129)
- [FD_FAMILY](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean) — Concrete localized family, not all-dimensional pure Rn singular lift.
  - [`MethbokeAddon.FDSN.localizedPairVelocity_compactCorrection`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L23-L28)
  - [`MethbokeAddon.FDSN.localizedPairForce_compactCorrection`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L36-L41)
  - [`MethbokeAddon.FDSN.localizedPairVelocity_terminal_blowup`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L57-L61)
  - [`MethbokeAddon.FDSN.localizedPair_exactRealization`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L107-L113)
- [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean) — Native periodic Fourier foundation; weights, solenoidality and graph completion remain.
  - [`UnitAddTorus.span_mFourier_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L134-L135)
  - [`UnitAddTorus.span_mFourierLp_closure_eq_top`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L219-L220)
  - [`UnitAddTorus.orthonormal_mFourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L226-L226)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [FD_HIST_BUMP](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/TimeBump.lean) — Audited time-bump witness supply for smooth manufactured corrections.
  - [`MethbokeAddon.FDSN.exists_normalized_time_bump`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/TimeBump.lean#L24-L31)
- [FD_HIST_RESIDUAL](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Audited pressure-form residual transfer in original 3D contract. Not an all-dimensional adapter.
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)
- [MB_LERAY_SYMBOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean) — Actual 3D Leray symbol algebra and norm bound; prove dimension-general scalar-weighted multiplier and zero-frequency conventions.
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_formula`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L41-L43)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.norm_leraySymbol_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L69-L70)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_idempotent`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L79-L80)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_eq_self_iff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L87-L88)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L93-L94)

**Structural references:** None.

**Remaining interface:** Construct actual smooth periodic and compact Euclidean bump witnesses in all finite n>=2.

**Status:** NOT_RUN.

## M94

**M9.4 — FDSN_PINNED_R3_T3_SINGULAR_SEEDS**

Import exact external theorem statements and witness properties at openai/NavierStokesAndEuler commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd, including original support, force, zero-datum and nonexistence scope. Pinned source declarations were read, but not independently compiled or audited in this project.

**Prerequisites:** Independent core / external adapter.

**Scope:** Match pinned upstream seed definitions, viscosity, support, zero initial datum and competitor classes; independently verify exact import when authorized.

1. Expand exact upstream seed contracts and competitor definitions.
2. Match native viscosity, trace, support and nonexistence scope.
3. Prepare source-bound import and independent Netcup verification; historical seed-to-family is not seed existence.

**Sources:**

- [FD_SEED_R3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean) — Original finite-energy competitor exclusion and compact force scope; pinned source only.
  - [`NavierStokesR3.theorem_1_1_with_dissipation`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean#L66-L77)
- [FD_SEED_T3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean) — Original smooth periodic competitor exclusion; pinned source only.
  - [`NavierStokes.PeriodicPaper.periodic_corollary`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean#L155-L155)
- [FD_PERIODIC](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean) — Periodic singular-seed conditional family, not a seed-existence theorem.
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L75-L77)
  - [`MethbokeAddon.FDSN.FDSN`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L81-L82)
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY_fixed_frame`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L87-L90)
- [FD_R3](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean) — R3 family source; retain its hypotheses.
  - [`MethbokeAddon.FDSNR3.FDSN_R3`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean#L32-L33)
- [FD_HIST_T3_ROOT](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean) — Audited seed-to-family implication only.
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean#L75-L77)
- [FD_HIST_R3_ROOT](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean) — Audited original whole-space Seed-to-Family, rapid decay, not necessarily compact spatial forcing. Seed existence and higher-dimensional transverse lift remain open.
  - [`MethbokeAddon.FDSNR3.FDSN_R3`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean#L32-L33)

**Structural references:** None.

**Remaining interface:** Match pinned external seed statements, force support, competitor classes and initial trace; independent audit not yet done.

**Status:** NOT_RUN.

## M95

**M9.5 — FDSN_PERIODIC_ALL_DIMENSIONAL_SUSPENSION**

For n>=3 use u_n(t,x',y)=(u_3(t,x'),0), p_n=p_3, f_n=(f_3,0) on T^3 x T^(n-3). Verify div, Laplacian, convection, support in time, zero datum and unchanged singular time. Use native smooth uniqueness for nonexistence of a global competitor.

**Prerequisites:** M9.4, M9.1.

**Scope:** Periodic product extension with native n-D smooth uniqueness; do not derive n-D uniqueness from a 3D-only theorem.

1. Extend seed constantly in transverse torus coordinates.
2. Verify differential identities, trace, force support and terminal obstruction.
3. Prove native n-dimensional uniqueness for competitor exclusion.

**Sources:**

- [FD_SEED_T3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean) — Original smooth periodic competitor exclusion; pinned source only.
  - [`NavierStokes.PeriodicPaper.periodic_corollary`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean#L155-L155)
- [FD_PERIODIC](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean) — Periodic singular-seed conditional family, not a seed-existence theorem.
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L75-L77)
  - [`MethbokeAddon.FDSN.FDSN`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L81-L82)
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY_fixed_frame`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L87-L90)
- [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Literal forced residual algebra in source scope; lift dimensions explicitly.
  - [`MethbokeAddon.FDSN.native_laplacian_add`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L45-L47)
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)
  - [`MethbokeAddon.FDSN.native_residual_momentum_on_open_slab`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L117-L129)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [FD_HIST_T3_ROOT](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean) — Audited seed-to-family implication only.
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean#L75-L77)
- [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) — Exact overlap uniqueness in periodic native initial-front class.
  - [`MethbokeAddon.WeakFouriermanB.initial_front_restrict`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L29-L32)
  - [`MethbokeAddon.WeakFouriermanB.initial_classical_front_unique`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean#L135-L140)

**Structural references:** None.

**Remaining interface:** Prove constant transverse torus extension, unchanged singular time and native uniqueness.

**Status:** NOT_RUN.

## M96

**M9.6 — FDSN_R3_CYLINDRICAL_TRANSFER**

For R^3 x T^m, extend the compact finite-energy seed constantly in transverse compact directions. Preserve energy up to the torus volume and source-class uniqueness. Do not equate this domain with pure R^(3+m).

**Prerequisites:** M9.4, M9.1.

**Scope:** Cylindrical R³×T^m finite transverse volume and source-class uniqueness, not pure R^(3+m).

1. Extend constantly over compact transverse torus.
2. Use product integration for finite energy and dissipation.
3. Establish product-domain competitor uniqueness or exact adapter; not pure Euclidean lift.

**Sources:**

- [FD_SEED_R3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean) — Original finite-energy competitor exclusion and compact force scope; pinned source only.
  - [`NavierStokesR3.theorem_1_1_with_dissipation`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean#L66-L77)
- [FD_R3](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean) — R3 family source; retain its hypotheses.
  - [`MethbokeAddon.FDSNR3.FDSN_R3`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean#L32-L33)
- [ML_PRODUCT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean) — Product-null/Fubini candidate; fully qualified namespace must be checked before imports.
  - [`MeasureTheory.Measure.measure_prod_null_of_ae_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L384-L385)
  - [`MeasureTheory.Measure.measure_prod_null`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean#L399-L400)
- [ML_L2](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean) — Hilbert L2 module.
  - [`MeasureTheory.memLp_two_iff_integrable_sq_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L45-L46)
  - [`MeasureTheory.L2.inner_def`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L137-L137)
  - [`MeasureTheory.L2.innerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L190-L190)
  - [`MeasureTheory.L2.integrable_inner`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean#L172-L172)
- [FD_HIST_R3_ROOT](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean) — Audited original whole-space Seed-to-Family, rapid decay, not necessarily compact spatial forcing. Seed existence and higher-dimensional transverse lift remain open.
  - [`MethbokeAddon.FDSNR3.FDSN_R3`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean#L32-L33)

**Structural references:** None.

**Remaining interface:** Finite transverse-volume cylindrical extension, not pure Rn.

**Status:** NOT_RUN.

## M97

**M9.7 — FDSN_PREFIX_SINGULAR_FAMILIES**

Apply zero-trace solenoidal h supported strictly before a restart s<T_*=1. Derive exact smooth compact-time force compensation, unchanged tail, infinite-dimensional velocity-force family, and distinct forces under the stated uniqueness assumptions. On R^3 preserve spatial compact support using the unprojected force formula and the source energy scope.

**Prerequisites:** M9.1, M9.4.

**Scope:** Apply prefix-supported deformations, retain exact tail and source admissibility, with distinct-force proof conditional on stated uniqueness. Product-domain instances consume M9.5/M9.6 separately.

1. Choose independent smooth solenoidal prefix deformations.
2. Apply full residual compensation and preserve identical tail and support.
3. Use stated uniqueness for distinct forces and transfer terminal obstruction.

**Sources:**

- [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Literal forced residual algebra in source scope; lift dimensions explicitly.
  - [`MethbokeAddon.FDSN.native_laplacian_add`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L45-L47)
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)
  - [`MethbokeAddon.FDSN.native_residual_momentum_on_open_slab`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L117-L129)
- [FD_FAMILY](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean) — Concrete localized family, not all-dimensional pure Rn singular lift.
  - [`MethbokeAddon.FDSN.localizedPairVelocity_compactCorrection`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L23-L28)
  - [`MethbokeAddon.FDSN.localizedPairForce_compactCorrection`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L36-L41)
  - [`MethbokeAddon.FDSN.localizedPairVelocity_terminal_blowup`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L57-L61)
  - [`MethbokeAddon.FDSN.localizedPair_exactRealization`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L107-L113)
- [FD_PERIODIC](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean) — Periodic singular-seed conditional family, not a seed-existence theorem.
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L75-L77)
  - [`MethbokeAddon.FDSN.FDSN`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L81-L82)
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY_fixed_frame`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean#L87-L90)
- [FD_R3](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean) — R3 family source; retain its hypotheses.
  - [`MethbokeAddon.FDSNR3.FDSN_R3`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean#L32-L33)
- [FD_HIST_FAMILY](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean) — Audited localized same-seed family and terminal behavior, with support hypotheses retained.
  - [`MethbokeAddon.FDSN.localizedPair_exactRealization`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L107-L113)
  - [`MethbokeAddon.FDSN.localizedPairVelocity_terminal_blowup`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L57-L61)
- [FD_HIST_T3_ROOT](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean) — Audited seed-to-family implication only.
  - [`MethbokeAddon.FDSN.FEFFERMAN_D_SPECTRAL_NONRIGIDITY`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean#L75-L77)
- [FD_HIST_R3_ROOT](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean) — Audited original whole-space Seed-to-Family, rapid decay, not necessarily compact spatial forcing. Seed existence and higher-dimensional transverse lift remain open.
  - [`MethbokeAddon.FDSNR3.FDSN_R3`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean#L32-L33)

**Structural references:** None.

**Remaining interface:** Prefix deformation preserves exact tail, admissibility and distinct-force conditions.

**Status:** NOT_RUN.

## M98

**M9.8 — FDSN_TRANSVERSE_FLAT_RESIDUAL_LIFT**

For pure R^n with n>3, construct a finite-energy solenoidal transverse lift of the R3 singular seed with force smoothly extending through T_*. Constant extension has infinite energy and naive cutoff creates uncontrolled singular collar residuals. Retain TFRL_n as a separate unresolved scope-extension obligation, not a premise of the established graph action or periodic extension.

**Prerequisites:** M9.4.

**Scope:** TFRL_n: pure Euclidean finite-energy transverse flat-residual lift through terminal time. Not a prerequisite of M9.1–M9.7 or M10.

1. Reject constant extension on infinite transverse volume.
2. Compute cutoff collar residual including quadratic, Laplacian and pressure terms.
3. Require actual finite-energy solenoidal correction with smooth terminal force and preserved obstruction; no such construction established.

**Sources:**

- [FD_SEED_R3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean) — Original finite-energy competitor exclusion and compact force scope; pinned source only.
  - [`NavierStokesR3.theorem_1_1_with_dissipation`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean#L66-L77)
- [FD_R3](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean) — R3 family source; retain its hypotheses.
  - [`MethbokeAddon.FDSNR3.FDSN_R3`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean#L32-L33)
- [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Literal forced residual algebra in source scope; lift dimensions explicitly.
  - [`MethbokeAddon.FDSN.native_laplacian_add`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L45-L47)
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)
  - [`MethbokeAddon.FDSN.native_residual_momentum_on_open_slab`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L117-L129)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [FD_HIST_R3_ROOT](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean) — Audited original whole-space Seed-to-Family, rapid decay, not necessarily compact spatial forcing. Seed existence and higher-dimensional transverse lift remain open.
  - [`MethbokeAddon.FDSNR3.FDSN_R3`](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean#L32-L33)

**Structural references:** None.

**Remaining interface:** OPEN TFRL_n: finite-energy transverse solenoidal lift with force smoothly extending at T*, no naive cutoff argument.

**Status:** NOT_RUN.

## M101

**M10.1 — FORCED_CRITICAL_DIRECTIONAL_ENERGY**

In H_n=dot H^(n/2-1), V_n=dot H^(n/2), V'_n=dot H^(n/2-2) with the appropriate pivot pairing, let Y=||u||_H^2, Z=||u||_V^2, e=u/||u||_H and J(u)v=-nu Av-B(u,v)-B(v,u). With lambda=2 Re<J(u)e,e>_H, rho=[lambda]_+, sigma=[-lambda]_+, prove 2Y'+2nu Z-4Re<f,u>_(V',V)=lambda Y and Y'+(nu/2)Z<=(rho/2)Y+(2/nu)||f||_(V')^2. Handle zero states separately.

**Prerequisites:** M4.2.

**Scope:** Critical directional energy in the stated homogeneous pivot pairing; explicit norm/low-frequency conventions, actual forced equation, zero-state handling.

1. Define normalized state, J, lambda and positive/negative rates with zero convention.
2. Differentiate critical energy in calibrated pivot pairing and use J(u)u identity.
3. Apply Young inequality with exact coefficients.

**Sources:**

- [L_MODES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean) — Finite real spectral modes; primitive and completion must be calibrated.
  - [`AttackOnStokes.GGH_FINITE_SPECTRAL_STOKES_DIFFERENTIAL`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L183-L193)
  - [`AttackOnStokes.GGH_STOKES_INHOMOGENEOUS_ENERGY_BUDGET`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L234-L246)
  - [`AttackOnStokes.GGH_STOKES_FORCED_MODE_CONSTRUCTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L295-L299)
- [MB_EH_ALG](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean) — Physical Ehrenfest algebra; not the GGH log-amplitude normalized state identity without adapter.
  - [`MethbokeAddon.EhrenfestObstruction.transport_multiplication_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L30-L35)
  - [`MethbokeAddon.EhrenfestObstruction.hamiltonian_multiplication_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L43-L48)
  - [`MethbokeAddon.EhrenfestObstruction.normalized_hamiltonian_commutator`](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean#L57-L64)
- [Q_FOURIER](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean) — Physical periodic Fourier and critical half-order infrastructure.
  - [`QuasiFeffermanB.physicalEnergy_eq_toLp_norm_sq`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L19-L21)
  - [`QuasiFeffermanB.datumFourierCoeff_tendsto_of_L2`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L55-L62)
  - [`QuasiFeffermanB.physicalH1_cutoff_bounds`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L72-L75)
  - [`QuasiFeffermanB.physicalH1_mem_halfSobolev`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean#L241-L244)
- [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean) — Sobolev calculus/readout; local hypotheses and smooth solution chart must be matched.
  - [`MethbokeAddon.WeakFouriermanB.local_sobolevScale_contDiffOn_nat`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L58-L66)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.physical_equation`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L250-L253)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.velocity_smoothSigmaZero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L262-L264)
  - [`MethbokeAddon.WeakFouriermanB.LocalSobolevFlow.initial_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean#L268-L271)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [FD_HIST_ENERGY](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean) — Audited finite complex-mode energy/work estimates; does not supply native critical continuation.
  - [`MethbokeAddon.FDSN.complex_forced_energy_bound`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean#L88-L91)
  - [`MethbokeAddon.FDSN.complex_work_le_normSq`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean#L80-L81)
- [MB_LERAY_SYMBOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean) — Actual 3D Leray symbol algebra and norm bound; prove dimension-general scalar-weighted multiplier and zero-frequency conventions.
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_formula`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L41-L43)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.norm_leraySymbol_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L69-L70)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_idempotent`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L79-L80)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_eq_self_iff`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L87-L88)
  - [`MethbokeAddon.QuasiFeffermanA.LerayMultiplier.leraySymbol_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean#L93-L94)
- [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean) — 3D physical L² solenoidality and Fourier-transverse characterization. Not a complete all-dimensional Sobolev projection theorem.
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.solenoidal_iff_fourier_transverse`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L271-L273)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_eq_self_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L281-L282)
  - [`MethbokeAddon.QuasiFeffermanA.LeraySolenoidal.realLeray_range_iff_solenoidal`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean#L287-L288)

**Structural references:** None.

**Remaining interface:** Native critical directional energy and forcing pivot pairing, including zero-state convention.

**Status:** NOT_RUN.

## M102

**M10.2 — FORCED_INTRINSIC_ACTION_CONTINUATION**

Finite integral rho over a finite physical horizon plus admissible critical forcing gives bounded critical energy, integrated dissipation, L4_t H^((n-1)/2) and the graph/continuation criterion. A smooth force extending through a finite singular endpoint forces infinite action, provided the exact native continuation adapter is established.

**Prerequisites:** M10.1, M4.3.

**Scope:** Forced critical action continuation under the forcing hypotheses; homogeneous-to-inhomogeneous comparison must be calibrated where used.

1. Apply integrating factor to bound energy and integrated dissipation.
2. Interpolate L⁴ critical norm and bound nonlinear forcing; calibrate low frequencies.
3. Apply native forced continuation; contraposition yields divergent action at genuine singularity.

**Sources:**

- [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Finite causal inverse, not a native Stokes proof.
  - [`AttackOnStokes.GGH_FINITE_CELL_INVERSE`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L548-L553)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L625-L631)
  - [`AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_FINITE_CELLS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L642-L648)
  - [`AttackOnStokes.GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L811-L813)
  - [`AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean#L866-L871)
- [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Conditional H1 continuation; not a universal critical bound.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [Q_ADMIT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean) — Admission theorem; exact spectral/caloric premises must be supplied.
  - [`QuasiFeffermanB.EXACT_H1_ADMISSION_OF_SPECTRAL_CALORIC_BUDGET`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean#L18-L29)
- [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — FTC and scalar integral identities.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean) — Audited continuation conditional on uniform H1 in native periodic context; not the all-dimensional critical continuation target.
  - [`MethbokeAddon.WeakFouriermanB.maximal_classical_lifetime_eq_top_of_uniform_H1`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean#L42-L46)
- [MB_DUHAMEL_INT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean) — Physical 3D heat integral with L² forcing and continuous L² output; not forced maximal regularity at critical Sobolev weights.
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_integrand_aestronglyMeasurable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L80-L83)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_integrand_intervalIntegrable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L117-L121)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_ae_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L137-L141)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_norm_le_sqrt_horizon`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L211-L216)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_continuousOn`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L306-L309)

**Structural references:** None.

**Remaining interface:** Finite intrinsic action yields native critical continuation under forcing hypotheses.

**Status:** NOT_RUN.

## M103

**M10.3 — FORCED_UNIT_COMPENSATION_IDENTITY**

For restart s let A_s(t)=integral_s^t rho and q_s=exp(-A_s). Then q_s'=-rho q_s and q_s(t)+integral_s^t q_s(r)rho(r)dr=1. For v=q_s^(1/4)u the weighted identity is d||v||_H^2/dt+nu||v||_V^2+(sigma/2)||v||_H^2=2q_s^(1/4)Re<f,v>. This compactifies the critical energy, not the physical velocity.

**Prerequisites:** M10.1.

**Scope:** Scalar q'+rho q=0 and integral unit law can be built independently; full weighted velocity identity uses M10.1.

1. Construct AC action and exponential q; derive q'=-rho q.
2. Integrate exact scalar unit law.
3. Differentiate weighted energy q^(1/2)Y and cancel positive rate.

**Sources:**

- [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — FTC and scalar integral identities.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)
- [ML_EXP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean) — Exponential chain rule.
  - [`Real.hasDerivAt_exp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean#L267-L267)
- [L_DECAY](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean) — Abstract scalar decay, not the native oriented Osgood flux estimate.
  - [`AttackOnStokes.scalarDecay_of_deriv_le`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L17-L20)
  - [`AttackOnStokes.exponentialSpeed_tail`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L57-L62)
  - [`AttackOnStokes.targetHit_of_exponentialBounds`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L91-L97)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [ML_FTC_PRIMITIVE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — Classical interval primitive under integrability and continuity hypotheses; use smooth approximation, not an unjustified everywhere derivative of L² forcing.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1140-L1142)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)
- [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean) — Scalar absolutely-continuous FTC and product law; general vector-valued weak-time derivative realization remains.
  - [`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L225-L227)
  - [`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L245-L248)

**Structural references:** HV_CONTRACT.

**Remaining interface:** Scalar unit law and weighted energy compactification; not physical velocity regularity.

**Status:** NOT_RUN.

## M104

**M10.4 — FORCED_TERMINAL_TRACE_ONE**

Use P_u=|e_u><e_u| for u!=0 (zero otherwise), rho=0 at u=0, and dPi_s=q_s rho P_u dt. Its trace is 1-q_s(t) on [s,t]. At a finite endpoint, Tr Pi_s([s,T_*))=1 iff A_s(T_*-) is infinite. Actual singularity gives trace one only through M10.2; normalization alone is not a singularity construction.

**Prerequisites:** M10.3.

**Scope:** Trace-class-valued measure and exact mass-one iff infinite action. Actual singularity implication additionally consumes M10.2.

1. Construct measurable rank-one trace-class projection with zero convention.
2. Integrate in trace norm using scalar unit law; justify trace interchange.
3. Pass to terminal limit; mass one iff infinite action, singularity implication uses M10.2.

**Sources:**

- [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — FTC and scalar integral identities.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)
- [ML_EXP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean) — Exponential chain rule.
  - [`Real.hasDerivAt_exp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean#L267-L267)
- [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) — Bochner integral foundation.
  - [`MeasureTheory.integral_add`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L237-L238)
  - [`MeasureTheory.integral_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L261-L262)
  - [`MeasureTheory.integral_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L275-L276)
  - [`MeasureTheory.integral_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L246-L247)
  - [`MeasureTheory.norm_integral_le_integral_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L934-L934)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [ML_FTC_PRIMITIVE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean) — Classical interval primitive under integrability and continuity hypotheses; use smooth approximation, not an unjustified everywhere derivative of L² forcing.
  - [`intervalIntegral.integral_hasDerivAt_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L727)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1140-L1142)
  - [`intervalIntegral.integral_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1148-L1149)
- [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean) — Scalar absolutely-continuous FTC and product law; general vector-valued weak-time derivative realization remains.
  - [`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L225-L227)
  - [`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L245-L248)

**Structural references:** HV_MEASURE, HV_RESOLVENT.

**Remaining interface:** Rank-one trace-class measure, exact trace and limit; terminal mass one iff infinite action.

**Status:** NOT_RUN.

## M105

**M10.5 — FORCED_FDSN_TERMINAL_HERGLOTZ_INVARIANCE**

For prefix-supported h ending by restart s, the exact tail equality of u,f preserves rho, P_u and Pi_s. Its Herglotz transform and moments coincide. If action diverges at finite T_*, the scalar trace measure has support supremum T_* and moment-root limit T_*. The family of all restart measures is not asserted invariant at times before the deformation ends.

**Prerequisites:** M9.7, M10.4.

**Scope:** Tail identity, trace/resolvent/moments and support-root limit; no invariance for earlier restarts.

1. Identify rates, projections and measure on identical restarted tail.
2. Integrate resolvent and polynomial kernels with correct Herglotz sign.
3. Use positive mass in every terminal neighborhood to squeeze moment roots to T*.

**Sources:**

- [FD_FAMILY](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean) — Concrete localized family, not all-dimensional pure Rn singular lift.
  - [`MethbokeAddon.FDSN.localizedPairVelocity_compactCorrection`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L23-L28)
  - [`MethbokeAddon.FDSN.localizedPairForce_compactCorrection`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L36-L41)
  - [`MethbokeAddon.FDSN.localizedPairVelocity_terminal_blowup`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L57-L61)
  - [`MethbokeAddon.FDSN.localizedPair_exactRealization`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L107-L113)
- [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean) — Literal forced residual algebra in source scope; lift dimensions explicitly.
  - [`MethbokeAddon.FDSN.native_laplacian_add`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L45-L47)
  - [`MethbokeAddon.FDSN.native_residual_momentum_at`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L76-L86)
  - [`MethbokeAddon.FDSN.native_divergence_add_zero`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L107-L111)
  - [`MethbokeAddon.FDSN.native_residual_momentum_on_open_slab`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean#L117-L129)
- [HV_RESOLVENT](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean) — Scalar measure-resolvent source; sign convention and trace-class adapter needed.
  - [`RH_HilbertLimit.TwoRoutes.MeasureResolvent.resolvent`](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean#L34-L34)
  - [`RH_HilbertLimit.TwoRoutes.MeasureResolvent.resolvent_im_nonpos`](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean#L88-L90)
  - [`RH_HilbertLimit.TwoRoutes.MeasureResolvent.iteratedDeriv_resolvent`](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean#L44-L49)
- [HV_MEASURE](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/HausdorffMeasure.lean) — Positive moment functional construction; does not prove radial null frontier.
  - [`RH_HilbertLimit.TwoRoutes.continuousBernsteinAverage_mono`](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/HausdorffMeasure.lean#L87-L90)
  - [`RH_HilbertLimit.TwoRoutes.hausdorffValue_mono`](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/HausdorffMeasure.lean#L156-L158)
- [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) — Bochner integral foundation.
  - [`MeasureTheory.integral_add`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L237-L238)
  - [`MeasureTheory.integral_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L261-L262)
  - [`MeasureTheory.integral_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L275-L276)
  - [`MeasureTheory.integral_finsetSum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L246-L247)
  - [`MeasureTheory.norm_integral_le_integral_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L934-L934)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [FD_HIST_FAMILY](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean) — Audited localized same-seed family and terminal behavior, with support hypotheses retained.
  - [`MethbokeAddon.FDSN.localizedPair_exactRealization`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L107-L113)
  - [`MethbokeAddon.FDSN.localizedPairVelocity_terminal_blowup`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean#L57-L61)

**Structural references:** QQ_HERG, AH_MOMENTS.

**Remaining interface:** Exact restarted-tail invariance; resolvent convention and scalar/trace-class moment support-root adapter.

**Status:** NOT_RUN.

## M106

**M10.6 — FORCED_CLOSED_CRITICAL_ADMISSION_BUDGET**

Retain the source's forced Stokes-reference cutoff system U_t+nu AU=f, w_t+nu Aw+B(U,w)+B(w,U)+theta(||w||_H^2)B(w,w)=-B(U,U). Let kappa=nu-K_n sup_q sqrt(q)theta(q)>0, theta=1 on [0,r_theta^2]. Define beta_U=(2K_n^2/kappa)||U||_V^2, Theta_U(t)=integral_t^T beta_U, D(t)=e^(Theta_U(t))||w||_H^2+(2/kappa)integral_t^T e^(Theta_U(r))||B(U,U)||_(V')^2 dr. Under the source's critical estimates D'<=-kappa e^Theta_U||w||_V^2. The normalized budget D/r_theta^2<=1 is forward invariant and gives theta=1 and exact forced readout, including the closed boundary D/r_theta^2=1. The all-time version requires the corresponding integrability and modified continuation. No equivalence to the terminal mass-one law or universal singular threshold.

**Prerequisites:** M4.1, M4.2, M10.1.

**Scope:** Separate forced cutoff budget and modified-flow continuation, including equality. Do not equate to M10.4.

1. Construct forced Stokes reference and cutoff modified flow.
2. Differentiate exact weighted budget using stated critical estimates and constants.
3. Use closed invariant bound to remove cutoff; establish actual continuation separately.

**Sources:**

- [L_HEAT_BUDGET](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean) — Abstract heat-budget core; distinct from forced terminal mass one.
  - [`AttackOnStokes.heatBudget_unit_iff`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean#L16-L17)
  - [`AttackOnStokes.heatBudget_forwardInvariant`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean#L27-L32)
  - [`AttackOnStokes.heatBudget_frontier_enters_strict`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean#L40-L45)
  - [`AttackOnStokes.heatBudget_error_inside`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean#L53-L57)
- [L_RESPONSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean) — Abstract strict-response graph hit.
  - [`AttackOnStokes.criticalResponse_fixedPoint`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L15-L19)
  - [`AttackOnStokes.criticalResponse_targetHit`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean#L93-L95)
- [L_MODES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean) — Finite real spectral modes; primitive and completion must be calibrated.
  - [`AttackOnStokes.GGH_FINITE_SPECTRAL_STOKES_DIFFERENTIAL`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L183-L193)
  - [`AttackOnStokes.GGH_STOKES_INHOMOGENEOUS_ENERGY_BUDGET`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L234-L246)
  - [`AttackOnStokes.GGH_STOKES_FORCED_MODE_CONSTRUCTION`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean#L295-L299)
- [MB_DUHAMEL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean) — H1/L2 native candidate; critical all-dimensional graph adapter pending.
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_norm_le`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L96-L97)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_zero_trace`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L102-L104)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamelOperator.duhamelL2Operator_toLp_apply`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean#L110-L113)
- [Q_ADMIT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean) — Admission theorem; exact spectral/caloric premises must be supplied.
  - [`QuasiFeffermanB.EXACT_H1_ADMISSION_OF_SPECTRAL_CALORIC_BUDGET`](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean#L18-L29)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.

- [MB_HIST_HEAT_TIME](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean) — Historically audited H1 free-heat input, positive-time H2 output, no H2 trace at t=0. Need forced critical H^(s-1) -> graph X_T adapter.
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_memLp_two`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L324-L326)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_enstrophy_dissipation`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L284-L288)
  - [`MethbokeAddon.QuasiFeffermanA.HeatTimeEnergy.heatTrajectory_norm_sq_integral_le`](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean#L333-L336)
- [FD_HIST_ENERGY](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean) — Audited finite complex-mode energy/work estimates; does not supply native critical continuation.
  - [`MethbokeAddon.FDSN.complex_forced_energy_bound`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean#L88-L91)
  - [`MethbokeAddon.FDSN.complex_work_le_normSq`](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean#L80-L81)
- [MB_DUHAMEL_INT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean) — Physical 3D heat integral with L² forcing and continuous L² output; not forced maximal regularity at critical Sobolev weights.
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_integrand_aestronglyMeasurable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L80-L83)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_integrand_intervalIntegrable`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L117-L121)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_ae_eq`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L137-L141)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_norm_le_sqrt_horizon`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L211-L216)
  - [`MethbokeAddon.QuasiFeffermanA.HeatDuhamel.duhamelL2_continuousOn`](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean#L306-L309)
- [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean) — Scalar absolutely-continuous FTC and product law; general vector-valued weak-time derivative realization remains.
  - [`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L225-L227)
  - [`AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean#L245-L248)

**Structural references:** None.

**Remaining interface:** Forced Stokes reference and cutoff budget, kappa positivity, closed unit boundary and modified continuation.

**Status:** NOT_RUN.

## M111

**M11.1 — PC_FINITE_FK_UNIT_ROOT**

Establish finite wired partition sums and a root of (R+1) C_R=Z_R.

**Prerequisites:** Independent core / external adapter.

**Scope:** Finite wired sums and root relation.

1. Define finite wired partition and connectivity sums with positive denominator.
2. Establish continuity and crossing hypotheses.
3. Select root and multiply by partition sum.

**Sources:**

- [FK_FINITE](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean) — Finite FK algebra, not physical infinite-volume identification.
  - [`IsingCriticality.probabilityOfActivity_strictMonoOn`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean#L36-L37)
  - [`IsingCriticality.pottsPartition_pos`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean#L102-L104)
  - [`IsingCriticality.restrictedPartition_pos`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean#L178-L180)
- [FK_LIMIT](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean) — Conditional crossing/limit theorem; preserve physical sharpness and monotonicity hypotheses.
  - [`IsingCriticality.finiteRoot_exists`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L105-L107)
  - [`IsingCriticality.finiteRoots_tendsto_pcInf`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L183-L194)
  - [`IsingCriticality.canonicalWiredRoots_tendsto`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L303-L311)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.


**Structural references:** None.

**Remaining interface:** Finite wired partition and connectivity root identity at stated d,q.

**Status:** NOT_RUN.

## M112

**M11.2 — PC_SHARPNESS_LIMIT**

With the published FK sharpness/monotonicity and supercritical connectivity bounds, derive p_R->p_c(d,q). Preserve the exact FK hypotheses.

**Prerequisites:** M11.1.

**Scope:** Limit using exact external sharpness and monotonicity assumptions.

1. Use subcritical decay below p_c.
2. Use supercritical connectivity lower bound above p_c.
3. Squeeze roots by monotonicity; preserve exact external sharpness premises.

**Sources:**

- [FK_LIMIT](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean) — Conditional crossing/limit theorem; preserve physical sharpness and monotonicity hypotheses.
  - [`IsingCriticality.finiteRoot_exists`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L105-L107)
  - [`IsingCriticality.finiteRoots_tendsto_pcInf`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L183-L194)
  - [`IsingCriticality.canonicalWiredRoots_tendsto`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L303-L311)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.


**Structural references:** None.

**Remaining interface:** Supply exact physical FK sharpness, monotonicity and supercritical estimates; conditional source not full identification.

**Status:** NOT_RUN.

## M113

**M11.3 — PC_GGH_STRUCTURAL_UNIT_GATE**

Compare the two positive norm balance / unit-normalization architectures with GGH terminal laws, without identifying their observables or making this a dependency of the unforced or forced package.

**Prerequisites:** M11.1, M10.4.

**Scope:** Structural normalized-balance comparison only, not a proof of physical FK identification or a PDE–FK equivalence.

1. Write FK normalized positive sum balance.
2. Write separate GGH trace or budget unit identity.
3. Compare structure only, without identifying observables or implying PDE–FK equivalence.

**Sources:**

- [L_HEAT_BUDGET](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean) — Abstract heat-budget core; distinct from forced terminal mass one.
  - [`AttackOnStokes.heatBudget_unit_iff`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean#L16-L17)
  - [`AttackOnStokes.heatBudget_forwardInvariant`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean#L27-L32)
  - [`AttackOnStokes.heatBudget_frontier_enters_strict`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean#L40-L45)
  - [`AttackOnStokes.heatBudget_error_inside`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean#L53-L57)
- [L_GP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean) — Abstract positive Gram response identities.
  - [`AttackOnStokes.packetScore_completion`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L52-L55)
  - [`AttackOnStokes.packetScore_le_normalMass`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L79-L81)
  - [`AttackOnStokes.packetScore_optimum`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L86-L88)
  - [`AttackOnStokes.normalEquation_mass`](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean#L26-L29)
- [FK_FINITE](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean) — Finite FK algebra, not physical infinite-volume identification.
  - [`IsingCriticality.probabilityOfActivity_strictMonoOn`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean#L36-L37)
  - [`IsingCriticality.pottsPartition_pos`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean#L102-L104)
  - [`IsingCriticality.restrictedPartition_pos`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean#L178-L180)
- [FK_LIMIT](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean) — Conditional crossing/limit theorem; preserve physical sharpness and monotonicity hypotheses.
  - [`IsingCriticality.finiteRoot_exists`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L105-L107)
  - [`IsingCriticality.finiteRoots_tendsto_pcInf`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L183-L194)
  - [`IsingCriticality.canonicalWiredRoots_tendsto`](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean#L303-L311)
- [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt) — Frozen forced statements and source bounds.


**Structural references:** HV_GRAM, HV_MEASURE.

**Remaining interface:** Compare normalized balances only; no PDE–FK equivalence.

**Status:** NOT_RUN.

## Additional required construction endpoint — Characterisation of GGH

| Endpoint | Target | Planning prerequisites | Status |
| --- | --- | --- | --- |
| CH01 | [GGH_H12_SIGMA_ZERO_SMALL_INCLUSION](../docs/CHARACTERISATION.md) | Periodic critical M4.1, M4.2, M4.5 | A-Tierable mathematical candidate; native adapters pending, NOT_RUN |

[Machine-readable CH01 dossier](GGH_CHARACTERISATION.json). The original 47 bridge rows are preserved. Total: 48 construction targets, 45 nonoptional and 3 optional. CH01a–c are internal planning slots; no new proof verification.

**Native source references:** extracted module links now resolve to [LeanCutout/](../LeanCutout/README.md). Exact upstream source identities remain in [the cutout manifest](../LeanCutout/MANIFEST.json) and the machine-readable source records; historical audit links remain unchanged. Extracted source is not newly verified.
