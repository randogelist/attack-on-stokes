# Bridge interface and acceptance index — Round 11

**DETAILED B-TIER INDEX AVAILABLE: 47/47.** Mathematical contracts, not compiler-elaborated Lean types or proof certificates.

[47 construction dossiers](BRIDGE_DETAIL_INDEX.md) · [Native source refinements](BRIDGE_NATIVE_SOURCE_REFINEMENTS.md) · [Machine-readable interface index](BRIDGE_INTERFACE_INDEX.json)

| Coverage | Count |
| --- | ---: |
| canonical bridges | 47 |
| interface records | 47 |
| explicit input contracts | 47 |
| explicit output contracts | 47 |
| rejection gates | 47 |
| base source entries | 95 |
| supplement source entries | 12 |
| total source entries | 107 |
| total static header occurrences | 274 |
| total source reference occurrences | 375 |
| new verified bridges | 0 |

Each bridge has its own mathematical inputs, output contract, failure boundary and revision-linked source candidates. Reuse is optional. All proof statuses remain NOT_RUN.

## Navigation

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

**Input:** n≥2, ν,T>0, Ω=T^n or R^n, s=n/2−1. Real solenoidal H^s data (mean zero on torus) and f∈L²(0,T;H^(s−1)_σ). Fix physical Fourier normalization λ(ξ) for −Δ. For Euclidean space use inhomogeneous norms; keep real conjugacy and low-frequency treatment explicit.

**Output:** An actual trajectory u∈C([0,T];H^s_σ)∩L²(0,T;H^(s+1)_σ), weak u_t∈L² H^(s−1)_σ with u(0)=a and u_t+νAu=f. The coordinate map u↦(a,f) is a linear onto isometry in the graph norm ||u||²=||a||²+ν⁻¹||f||²_L². Prove completeness and uniqueness in this realized space.

**Reject if:** Reject a merely abstract completion lacking a native trace or weak equation, a finite-mode-only proof, or an uncalibrated change between λ(ξ)=|ξ|² and λ(ξ)=4π²|ξ|².

**Planning prerequisites:** Independent core / external adapter.

**Source catalog:** [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean), [L_MODES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean), [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [ML_L2](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean), [ML_LP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean), [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), [MB_HEAT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean), [Q_FOURIER](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean), [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean), [MB_HIST_HEAT_TIME](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean), [MB_HIST_HEAT_TRAJ](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean), [ML_FOURIER_TORUS_EXT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [ML_FOURIER_RN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean), [ML_LP_COMPLETE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean), [ML_FTC_PRIMITIVE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean), [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean), [MB_DUHAMEL_INT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean), [MB_LERAY_SYMBOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean), [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_HILBERT_SUM](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean), [ML_LP_SIMPLE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** WR05C: complete weighted solenoidal Fourier/Bochner graph and native trace; Rn low frequencies and n=2 separately.

## M42

**M4.2 — GGH_NATIVE_DUHAMEL_RESPONSE**

**Input:** M4.1 at fixed horizon; V=H^(s+1/2), bounded physical Leray projection, and actual retarded Stokes map. Use the same graph norm and Fourier weights; prove the product rather than assuming it.

**Output:** Bound B:X_T×X_T→L² H^(s−1), form symmetric signed Duhamel Q, and construct a bounded two-sided inverse R_u of L_u=Id−Q(u,−)−Q(−,u) for each u∈X_T by genuine causal orthogonal cells. Supply a uniform bound for R_u on every bounded graph-norm ball.

**Reject if:** Reject integer-order Sobolev alone as a fractional product proof; reject an inverse with only one side, fictitious cell cuts, or constants depending on unresolved spectral truncation.

**Planning prerequisites:** M4.1.

**Source catalog:** [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean), [MB_DUHAMEL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean), [ML_ORTHO](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/PiL2.lean), [ML_LP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean), [Q_FOURIER](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean), [MB_HIST_HEAT_TIME](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean), [ML_LP_COMPLETE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean), [MB_DUHAMEL_INT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean), [MB_LERAY_SYMBOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean), [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_GNS](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean), [ML_HILBERT_SUM](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean).

**Structural references (not proof inputs):** HV_GRAM.

**Remaining interface:** Prove native critical Sobolev product, causal cuts, diagonal smallness and bounded two-sided response.

## M43

**M4.3 — GGH_NATIVE_BOUNDED_LAYER_CONTINUATION**

**Input:** M4.2 and M4.5; actual graph equation and native critical-to-strong readout, small-data existence and uniqueness in stated class. Fixed T; data sequence converges in the admitted-domain topology required by the target.

**Output:** D_T^c is open, contains a neighborhood of zero, and actual solution map is locally continuous. For bounded graph witnesses with convergent data, use the exact midpoint inverse to obtain Cauchy convergence and a genuine solution at the limit; in particular smooth limiting data have the specified strong readout.

**Reject if:** Reject openness proved only for an abstract graph solution, closure inferred from a pointwise inverse without uniform bounded-layer estimates, or any deduction of full coverage from bounded-layer closure.

**Planning prerequisites:** M4.2, M4.5.

**Source catalog:** [L_ADMIT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean), [L_RESPONSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [Q_ADMIT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean), [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean), [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean).

**Native refinements:** [ML_IFT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Native small ball, openness, uniform bounded-layer response and continuation; not a global a priori bound.

## M44

**M4.4 — GGH_NATIVE_HORIZON_ADAPTER**

**Input:** Native regular solutions at the same initial datum over overlapping finite horizons, with restriction uniqueness. Alternative periodic 3D route: actual prefix and independently certified QFB tail at a fixed datum cutoff, with matching overlap.

**Output:** A compatible restriction family, and a single global trajectory when the family is cofinal; for the QFB alternative prove exact overlap and global gluing at that same datum.

**Reject if:** Reject replacing a missing prefix by eventual regularity, moving the cutoff along a homotopy, or using the 3D QFB formula in a different dimension/domain.

**Planning prerequisites:** M4.3.

**Source catalog:** [Q_CUT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean), [Q_RESTART](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean), [Q_TAIL](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean), [Q_ROOT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean), [BOOK_QFB](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean), [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [Q_HIST_ROOT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean), [Q_HIST_CONTRACT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean), [Q_HIST_SEM](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean), [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean), [MB_WFB_GLUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Compatible horizons with exact trace; QFB tail optional and limited to matched 3D periodic scope.

## M45

**M4.5 — GGH_SMOOTH_CORE_CALIBRATION**

**Input:** M4.1; smooth solenoidal initial core and time/spatial forcing core with the exact real/mean-zero constraints. Use dense L² approximations in the appropriate weighted coordinates.

**Output:** Closure of the smooth datum core in H_c equals H_c; closure of smooth reference paths in X_T equals X_T, with exact trace compatibility. Reference paths are Stokes trajectories, not necessarily nonlinear NSE solutions.

**Reject if:** Reject spatial truncation that breaks divergence-free or reality, or continuity/compact convergence used as a substitute for weighted L² convergence.

**Planning prerequisites:** M4.1.

**Source catalog:** [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [ML_LP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean), [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean), [MB_R3_DATUM](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean), [MB_HIST_HEAT_TRAJ](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTrajectory.lean), [ML_FOURIER_TORUS_EXT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [ML_FOURIER_RN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean), [ML_LP_COMPLETE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean), [MB_R3_APPROX](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean), [MB_R3_CUTOFF](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean), [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_LP_SIMPLE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean), [ML_CONT_APPROX](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean), [ML_SMOOTH_APPROX](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Dense smooth solenoidal initial and reference-path cores in graph norm.

## M31

**M3.1 — GGH_EXACT_GRAPH_REGULARITY**

**Input:** An admitted representative with exact datum a and F(u)=E(a), in the native graph realization. For classical smoothness require the smooth readout class and corresponding critical-to-strong hypotheses.

**Output:** Actual ordinary NSE trajectory at the same initial trace, with native projected equation, compatible pressure and the declared strong/classical regularity through T.

**Reject if:** Reject an approximate residual, modified equation, or solution at a fallback datum as ordinary exact regularity for a.

**Planning prerequisites:** M4.2, M4.3, M4.5.

**Source catalog:** [L_RESPONSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean), [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean), [Q_ADMIT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean), [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Exact ordinary NSE graph/trace/strong regularity calibration.

## M32

**M3.2 — GGH_REGULARITY_HORIZON_COMPATIBILITY**

**Input:** M3.1 and either cofinal compatible finite-horizon availability or verified independent prefix-tail coverage and overlap at a fixed datum.

**Output:** A global regular solution with the exact initial datum; regularity on every required compact finite interval follows from actual matched witnesses.

**Reject if:** Reject extrapolation from one finite-horizon witness or eventual regularity alone.

**Planning prerequisites:** M3.1, M4.4.

**Source catalog:** [Q_CUT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean), [Q_RESTART](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean), [Q_TAIL](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean), [Q_ROOT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean), [BOOK_QFB](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean), [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [Q_HIST_ROOT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean), [Q_HIST_CONTRACT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean), [Q_HIST_SEM](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean), [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean), [MB_WFB_GLUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Finite-horizon uniqueness/gluing; optional QFB tail only in independently matched scope.

## M11

**M1.1 — GGH_SMOOTH_READOUT_RESTRICTION**

**Input:** W_T^∞ is the subtype of actual admitted representatives with smooth trace in S; D_T is the actual admitted smooth domain; native soundness and completeness on D_T.

**Output:** Raw readout W_T^∞→D_T is well-defined and onto, without assuming injectivity of raw witnesses.

**Reject if:** Reject defining admissibility circularly through the representation without identifying actual NSE solution regularity.

**Planning prerequisites:** M3.1, M4.5.

**Source catalog:** [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [MB_R3_DATUM](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean), [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Identify native smooth trace with exact GGH graph readout on the admitted domain.

## M12

**M1.2 — GGH_QUOTIENT_RETRACTION_SURJECTION**

**Input:** Onto W_T^∞→D_T; quotient by equal trace; nonempty D_T with an admitted seed a₀.

**Output:** Qrep_T≃D_T by induced readout; define P_T(a)=a on D_T and a₀ otherwise, Γ_T=π̄⁻¹P_T. Then Γ_T:S↠Qrep_T.

**Reject if:** Reject replacing D_T by S in the quotient bijection or assuming computable/continuous selection without proof.

**Planning prerequisites:** M1.1.

**Source catalog:** [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Transport quotient bijection and choose a regular seed; exact fidelity only on admitted data.

## M21

**M2.1 — GGH_SMOOTH_QUOTIENT_READOUT**

**Input:** Equal-trace quotient, actual soundness and on-domain representation completeness.

**Output:** π̄:Qrep_T→S is injective with image exactly D_T and inverse on the admitted subtype.

**Reject if:** Reject identifying raw witness set or the full ambient Hilbert trace with the smooth quotient.

**Planning prerequisites:** M1.2, M3.1.

**Source catalog:** [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean), [MB_R3_DATUM](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/DatumAdmission.lean), [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Native smooth quotient readout and image equality.

## M22

**M2.2 — GGH_EXACT_ADMITTED_READOUT**

**Input:** Specified total retraction P_T:S→D_T and quotient inverse Γ_T=π̄⁻¹P_T.

**Output:** π̄∘Γ_T=P_T and π̄Γ_T(a)=a iff a∈D_T.

**Reject if:** Reject an ambient identity theorem unless full coverage has independently been proved.

**Planning prerequisites:** M2.1.

**Source catalog:** [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean), [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Prove the composition equals the retraction, not identity on all S.

## M23

**M2.3 — GGH_ADMITTED_INJECTIVITY**

**Input:** M2.2 and π̄ injective; P_T fixes D_T and maps into D_T.

**Output:** Γ_T restricted to D_T is bijective; Injective(Γ_T on S) iff D_T=S.

**Reject if:** Reject silently promoting equivalence to ambient injectivity or unconditional NSE coverage.

**Planning prerequisites:** M2.2.

**Source catalog:** [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean), [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Restrict to admitted domain; ambient injectivity remains equivalent to coverage.

## M51

**M5.1 — GGH_SMOOTH_SOLENOIDAL_FRECHET_LIE**

**Input:** S is the specified compatible intersection of all safe Sobolev levels with countable seminorms, solenoidal and zero mean on torus; Euclidean smooth finite-energy H^∞ core.

**Output:** A complete metrizable locally convex real Lie algebra with [h,k]=(h·∇)k−(k·∇)h, jointly continuous in the Fréchet topology and preserving the constraints.

**Reject if:** Reject mere C∞ differentiability without completeness or failure to prove bracket closure, Jacobi, divergence and mean-zero preservation.

**Planning prerequisites:** Independent core / external adapter.

**Source catalog:** [ML_LIE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_GNS](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Prove projective-limit completeness, continuity, Jacobi, divergence-free and zero-mean preservation.

## M52

**M5.2 — GGH_NATIVE_SMOOTH_ATLAS_RESPONSE**

**Input:** a∈D_T, actual native U_T solution map, L_u invertible; compatible Banach solution maps at all safe Sobolev levels with overlapping uniqueness.

**Output:** Smooth-data solution chart in the declared Fréchet sense; J_a=R_u E, trace∘J_a=Id, continuous tangent isomorphism onto g_a=J_a(S), and bounded critical extension on H_c.

**Reject if:** Reject deriving Fréchet smoothness or topology from a set bijection or a single Banach IFT; demonstrate compatible neighborhood/derivative control in the actual chosen calculus.

**Planning prerequisites:** M4.2, M4.3, M2.1, M5.1.

**Source catalog:** [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [MB_DUHAMEL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean), [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean), [MB_HIST_WFB_SOB](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean), [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_IFT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Compatible safe-Sobolev chart differentiability and trace inverse.

## M53

**M5.3 — GGH_TRANSPORTED_TANGENT_LIE_METRIC**

**Input:** M5.1, M5.2; injective J_a with continuous inverse on smooth fibre, graph inner product.

**Output:** Transport the bracket and Lie adjoint representation via J_a; pull back graph inner product to a continuous positive-definite weak Hilbert metric on the smooth tangent fibre.

**Reject if:** Reject treating D_T itself as a vector/Lie space, identifying the bracket with symmetric Q, or asserting continuous bracket on all H_c.

**Planning prerequisites:** M5.1, M5.2.

**Source catalog:** [ML_LIE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/VectorField.lean), [ML_ADJOINT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** HV_GRAM.

**Remaining interface:** Transport bracket and metric through exact tangent isomorphism; not full Hilbert Lie algebra.

## M61

**M6.1 — GGH_SMOOTH_REFERENCE_HILBERT_DENSITY**

**Input:** Dense smooth data/forcing cores and onto Stokes isometry; E is the zero-forcing heat embedding.

**Output:** closure_X X_T^∞=X_T and closure_X E(S)=E(H_c), with E(H_c) closed.

**Reject if:** Reject merging the heat subspace with the whole graph space.

**Planning prerequisites:** M4.1, M4.5.

**Source catalog:** [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [ML_L2](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean), [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean), [ML_FOURIER_TORUS_EXT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [ML_FOURIER_RN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean), [MB_R3_APPROX](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean).

**Native refinements:** [ML_HILBERT_SUM](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean), [ML_LP_SIMPLE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean), [ML_CONT_APPROX](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean), [ML_SMOOTH_APPROX](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Transport actual smooth initial/forcing density by the native Stokes isometry.

## M62

**M6.2 — GGH_LOCAL_TANGENT_HILBERT_DENSITY**

**Input:** H_c complete, J_a bounded, trace bounded and trace∘J_a=Id, S dense in H_c.

**Output:** ||h||≤||trace||||J_a h||; J_a(H_c) closed and closure_X J_a(S)=J_a(H_c).

**Reject if:** Reject extrapolating bracket continuity or density in all X_T from tangent density.

**Planning prerequisites:** M4.5, M5.2.

**Source catalog:** [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [ML_L2](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean), [ML_ADJOINT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean), [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean), [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean), [ML_LP_COMPLETE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/LpSpace/Complete.lean).

**Native refinements:** [ML_HILBERT_SUM](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Bounded-below tangent lift using trace and completeness.

## M63

**M6.3 — GGH_ADMITTED_SMOOTH_DATA_DENSITY**

**Input:** D_T^c open in H_c, S dense, U_T continuous on D_T^c, native smooth lifting for smooth trace.

**Output:** closure relative to D_T^c of D_T^c∩S equals D_T^c, and smooth admitted solution trajectories are graph-dense in the admitted solution manifold.

**Reject if:** Reject density of admitted data in the entire ambient smooth or critical space without independent proof.

**Planning prerequisites:** M4.3, M4.5, M3.1.

**Source catalog:** [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_ADMIT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean), [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean), [MB_R3_APPROX](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/Approximation.lean), [MB_WFB_EXIST](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalExistence.lean).

**Native refinements:** [ML_IFT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean), [ML_SMOOTH_APPROX](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Native openness and continuity give density relative to admitted critical data only.

## M64

**M6.4 — GGH_OPEN_RADIAL_COMPONENTS_COUNTABLE**

**Input:** An open subset D of a real topological vector space; fixed nonzero θ and continuous τ↦exp(τ)θ.

**Output:** Open radial preimage A_θ has at most countably many interval components; their finite endpoints form a countable set, hence Lebesgue-null in ℝ.

**Reject if:** Reject ignoring unbounded components or assuming arbitrary closed boundary of an open set is countable.

**Planning prerequisites:** Independent core / external adapter.

**Source catalog:** [ML_CONNECTED](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean), [ML_COUNT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean), [ML_BOREL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean), [ML_RADIAL_INTERVAL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Rational-anchor enumeration of components of open log-amplitude sections.

## M65

**M6.5 — GGH_ACCESSIBLE_ENDPOINTS_BOREL**

**Input:** Open direction-amplitude preimage U; rational anchor r, open U_r, component endpoints α_r and β_r in extended reals.

**Output:** α_r upper semicontinuous and β_r lower semicontinuous on U_r; finite endpoint graphs Borel, and countable anchor union gives Borel accessible endpoint relation.

**Reject if:** Reject claiming arbitrary projection of a Borel set is Borel or overlooking finite-value restriction and relative anchor domain.

**Planning prerequisites:** M6.4.

**Source catalog:** [ML_COUNT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean), [ML_BOREL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean), [ML_POLISH](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean), [ML_CONNECTED](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean), [ML_RADIAL_INTERVAL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean), [ML_SEMICONT_BOREL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Prove upper/lower semicontinuity of interval endpoints and Borel finite graphs.

## M66

**M6.6 — GGH_FINITE_SECTION_NULL_FRONTIER**

**Input:** M6.4–M6.5; positive-dimensional finite real linear section V with induced Lebesgue measure. Use either polar formula or signed coordinate charts.

**Output:** Leb_V(V∩F_acc)=0. Chart route uses Borel preimages with countable radial fibres, product-nullity, bounded-box Lipschitz maps and finite-dimensional Hausdorff/volume identification.

**Reject if:** Reject deducing measure nullity only from countability on each ray without measurability and change-of-variables or treating entire nonadmitted set as null.

**Planning prerequisites:** M6.5.

**Source catalog:** [ML_PRODUCT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean), [ML_HAAR](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean), [ML_POLISH](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean), [ML_COUNT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean), [ML_NULL_COUNTABLE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Typeclasses/NullSingletonClass.lean), [ML_PROD_NULL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean), [ML_LIP_HAUSDORFF](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Hausdorff.lean), [ML_HAAR_REPR](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Exact polar integration or validated finite-dimensional charts; null radial sections imply null accessible frontier.

## M67

**M6.7 — GGH_NULL_FRONTIER_UNBOUNDED_WITNESSES**

**Input:** M4.3 bounded-layer closure and actual accessible finite endpoint a_* outside D_T; admitted data converge to a_* in the ambient topology.

**Output:** Every corresponding admitted witness sequence has ||u_j||_X→∞, since a bounded subsequence would imply admission of a_*. Independently retain finite-section nullity.

**Reject if:** Reject inferring blow-up from measure zero alone or inferring existence of an accessible endpoint.

**Planning prerequisites:** M6.6, M4.3.

**Source catalog:** [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [ML_PRODUCT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean), [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Combine M6.6 with native bounded-layer closure to force graph-norm escape.

## DU01

**DU01 — GGH_MISSING_DATUM_FIRST_OBSTRUCTION**

**Input:** Open admission D_T containing small-data ball, missing nonzero datum A∈S\D_T.

**Output:** Along λA there exists a first right endpoint λ_*∈(λ₀,1], with λ_*A∉D_T and approached by admitted data on that component.

**Reject if:** Reject manufacturing a missing datum from openness or small-data existence.

**Planning prerequisites:** M4.3, M6.4.

**Source catalog:** [L_ADMIT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalAdmission.lean), [ML_CONNECTED](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean), [ML_COUNT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean), [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean), [ML_RADIAL_INTERVAL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Order/Basic.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** QQ_GEOM.

**Remaining interface:** First accessible radial endpoint from a missing target and small-data openness.

## DU02

**DU02 — GGH_CONSTRUCTIVE_IFF_NOT_OBSTRUCTIVE**

**Input:** DU01, endpoint definition, specified P_T and M2.3 exact fidelity; fixed calibrated context.

**Output:** D_T=S iff F_acc=∅ iff ambient injectivity of Γ_T (equivalently of the retraction viewed into S).

**Reject if:** Reject claiming either side holds merely from equivalence.

**Planning prerequisites:** DU01, M2.3.

**Source catalog:** [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean), [L_REP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [ML_CONNECTED](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Connected/Basic.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Equivalence of full coverage, no endpoint and specified retraction injectivity.

## DU03

**DU03 — GGH_GLOBAL_BRANCH_ASSEMBLY**

**Input:** Coverage or actual exact admission at every required horizon, plus native uniqueness, or justified fixed-target periodic 3D QFB prefix-tail availability.

**Output:** Global exact-datum regularity by compatible horizon gluing or the exact matched tail alternative.

**Reject if:** Reject dropping the premise of all-horizon availability or treating QFB as a universal prefix theorem.

**Planning prerequisites:** M3.2.

**Source catalog:** [Q_TAIL](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean), [Q_CUT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean), [Q_RESTART](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean), [Q_ROOT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean), [BOOK_QFB](https://github.com/randogelist/Mathbook/blob/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean), [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [Q_HIST_ROOT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean), [Q_HIST_CONTRACT](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean), [Q_HIST_SEM](https://github.com/randogelist/Methlib/blob/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean), [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean), [MB_WFB_GLUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/MaximalTailGluing.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** All-horizon gluing or matching independently certified tail.

## EH01

**EH01 — GGH_NORMALIZED_EHRENFEST_GENERATOR**

**Input:** Nonzero admitted ray a=e^τθ, differentiable actual u, F(u)=Ea, real Hilbert X_T, symmetric bounded Q and bounded R_u.

**Output:** u'=u+R_uQ(u,u); ψ=u/||u||, G=R_u Q(u,−). Let S_G=(G+G*)/2, A_G=(G−G*)/2. Then ψ'=(A_G+[S_G,P_ψ])ψ with skew-adjoint generator.

**Reject if:** Reject changing log-amplitude to physical time, losing normalization or using the opposite commutator sign.

**Planning prerequisites:** M5.2.

**Source catalog:** [ML_ADJOINT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean), [MB_EH_ALG](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [L_GP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean).

**Native refinements:** [ML_IFT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean), [ML_RANK_ONE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean).

**Structural references (not proof inputs):** HV_GRAM.

**Remaining interface:** Derive the GGH normalized log-amplitude evolution and skew-adjoint lift, including signs.

## EH02

**EH02 — GGH_EHRENFEST_EXPECTATION_IDENTITY**

**Input:** EH01; W fixed bounded self-adjoint observable, ψ normalized and differentiable.

**Output:** q'=⟨ψ,[W,Acal]ψ⟩ in the real graph Hilbert space; equivalently the centered covariance with G. Identity observable gives derivative zero.

**Reject if:** Reject assuming fixed W if W depends on parameter, or dropping the normalization/covariance term.

**Planning prerequisites:** EH01.

**Source catalog:** [ML_ADJOINT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean), [MB_EH_ALG](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean), [L_GP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean).

**Native refinements:** [ML_RANK_ONE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean).

**Structural references (not proof inputs):** HV_GRAM, QQ_HERG.

**Remaining interface:** Differentiate bounded expectation with commutator and covariance.

## EH03

**EH03 — GGH_ARITHMETIC_ESCAPE_EQUIVALENCE**

**Input:** Actual regular unforced path, calibrated inhomogeneous Stokes norm, W=(1+λ(ξ))^(−(n−1)) in graph coordinates with physical λ, data near nonzero limit a_*.

**Output:** Positive bounded numerator E_W=⟨u,Wu⟩≤C and E_W≥c>0 near a_*; q_W=E_W/||u||² is comparable to ||u||⁻². Derive upper bound from native Fourier convolution and energy, not an arithmetic analogy.

**Reject if:** Reject uncalibrated Fourier weights, a lower bound at zero datum, or inference that prime labels encode arbitrary Euclidean frequencies.

**Planning prerequisites:** M4.1, M4.3, M6.7.

**Source catalog:** [Q_FOURIER](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean), [Q_TRACE](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean), [L_STOKES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M01/CriticalStokes.lean), [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [MB_R3_SMOOTH](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SmoothRepresentative.lean), [ML_FOURIER_TORUS_EXT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [ML_FOURIER_RN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/LpSpace.lean), [MB_R3_CUTOFF](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/R3Ehrenfest/SharpCutoff.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_HILBERT_SUM](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean).

**Structural references (not proof inputs):** AH_PRIME, AH_MOMENTS, HV_GRAM.

**Remaining interface:** Weighted numerator energy upper bound and nonvanishing trace lower bound; actual prime-fibre realization if used.

## EH04

**EH04 — GGH_EHRENFEST_INFINITE_FLUX_OBSTRUCTION**

**Input:** Actual accessible endpoint with q_W→0 from interior; fixed positive φ with divergent ∫₀¹dq/φ(q), appropriate local AC chain rule.

**Output:** Oriented signed renormalized flux tends to +∞ toward endpoint. For left endpoints reverse orientation; use limits of proper integrals, not formal subtraction at infinity.

**Reject if:** Reject claiming divergence creates a singular witness or using a right-endpoint sign for both orientations.

**Planning prerequisites:** EH02, EH03.

**Source catalog:** [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean), [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), [L_DECAY](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean), [R_DIFF](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/DIFFERENTIAL_CLOSURE.txt), [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean), [ML_FTC_PRIMITIVE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** MB_EH_ESCAPE, QQ_HERG.

**Remaining interface:** Divergent Osgood primitive and oriented flux at an actual accessible endpoint.

## EH05

**EH05 — GGH_EHRENFEST_OSGOOD_BRANCH_EQUIVALENCE**

**Input:** All native calibration and EH/DU support; AB63 is existence of finite nonnegative locally bounded K on all nonzero S dominating the positive negative radial rate divided by φ.

**Output:** Under these explicit premises AB63 iff full finite-horizon coverage, with forward no-escape (AB64) and reverse locally bounded rate from full coverage and local C¹. AB63 itself remains open.

**Reject if:** Reject treating the existence-equivalence as an unconditional independent a priori estimate, or allowing K only on already admitted data with uncontrolled boundary blow-up.

**Planning prerequisites:** EH04, DU02.

**Source catalog:** [R_DIFF](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/DIFFERENTIAL_CLOSURE.txt), [L_RETRACT](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M09/RegularRetraction.lean), [L_INVERSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** AH_BOUNDARY, HV_CONTRACT, QQ_GEOM.

**Remaining interface:** Exact majorant equivalence under native continuation; AB63 remains open.

## M91

**M9.1 — FDSN_FORCED_GRAPH_IDENTITY**

**Input:** Actual smooth pressure-form forced solution (u,p,f), ν>0, h smooth divergence-free, h(0)=0 with stated support.

**Output:** f_h=f+h_t−νΔh+(u·∇)h+(h·∇)u+(h·∇)h gives exact residual identity for u+h and fixed p, with preserved trace and support of force increment.

**Reject if:** Reject replacing full residual by nonlocal projected force when asserting compact support.

**Planning prerequisites:** Independent core / external adapter.

**Source catalog:** [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [FD_HIST_RESIDUAL](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** General-dimensional pressure-form quadratic residual identity with zero-trace divergence-free h.

## M92

**M9.2 — FDSN_ADDITIVE_ACTION_AND_FIBRES**

**Input:** M9.1 and unrestricted pressure-fixed graph with a specified additive space of permitted deformations; same initial trace for a fibre.

**Output:** Composition T_kT_h=T_(h+k), identity and inverse, free action via velocity, and transitivity on unrestricted same-trace fibre; projected quotient only with correct pressure identification.

**Reject if:** Reject claiming transitivity for support-restricted or other constrained subgroup without checking h=v−u belongs to it.

**Planning prerequisites:** M9.1.

**Source catalog:** [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean), [FD_FAMILY](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [FD_HIST_RESIDUAL](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Action composition, inverse and fibre transitivity on exact graph with pressure/scope fixed.

## M93

**M9.3 — FDSN_EXPLICIT_REGULAR_WITNESSES**

**Input:** Any finite n≥2, ν>0, time bump β supported strictly in positive time, smooth nonconstant compact spatial bump χ on R^n.

**Output:** Explicit nonzero globally regular periodic shear u=β sin(2πx₂)e₁ with f=(β'+4π²νβ)sin(2πx₂)e₁; Euclidean curl-bump velocity and manufactured pressure-form f. Verify PDE, trace, divergence, support and finite energy.

**Reject if:** Reject calling these regular examples singular witnesses or forgetting zero initial datum.

**Planning prerequisites:** M9.1.

**Source catalog:** [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean), [FD_FAMILY](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean), [ML_FOURIER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Fourier/AddCircleMulti.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [FD_HIST_BUMP](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/TimeBump.lean), [FD_HIST_RESIDUAL](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean), [MB_LERAY_SYMBOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean).

**Native refinements:** [ML_BUMP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Construct actual smooth periodic and compact Euclidean bump witnesses in all finite n>=2.

## M94

**M9.4 — FDSN_PINNED_R3_T3_SINGULAR_SEEDS**

**Input:** Pinned upstream commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd; expanded exact CandidateProperties/breakdown and competitor classes, including source force support/decay, viscosity, trace and domain.

**Output:** Source-bound adapter yielding only the exact R³/T³ seed and nonexistence properties supported by the upstream theorem. Separate independently audited import when authorized.

**Reject if:** Reject turning conditional FDSN seed-to-family into seed existence, or strengthening the upstream competitor class or support without proof.

**Planning prerequisites:** Independent core / external adapter.

**Source catalog:** [FD_SEED_R3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean), [FD_SEED_T3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean), [FD_PERIODIC](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean), [FD_R3](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean), [FD_HIST_T3_ROOT](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean), [FD_HIST_R3_ROOT](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Match pinned external seed statements, force support, competitor classes and initial trace; independent audit not yet done.

## M95

**M9.5 — FDSN_PERIODIC_ALL_DIMENSIONAL_SUSPENSION**

**Input:** Verified periodic 3D seed and native all-dimensional pressure-form equations; n≥3, transverse torus factor; corresponding uniqueness if excluding global competitors.

**Output:** Constant transverse extension on T^n with unchanged source singularity/nonextendibility criterion, exact PDE, trace and force support. Competitor exclusion only after the appropriate n-D uniqueness adapter.

**Reject if:** Reject inferring n-D uniqueness from a 3D theorem or asserting n=2 singularity.

**Planning prerequisites:** M9.4, M9.1.

**Source catalog:** [FD_SEED_T3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean), [FD_PERIODIC](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean), [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [FD_HIST_T3_ROOT](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean), [MB_WFB_UNIQUE](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Prove constant transverse torus extension, unchanged singular time and native uniqueness.

## M96

**M9.6 — FDSN_R3_CYLINDRICAL_TRANSFER**

**Input:** Verified R³ seed, compact transverse T^m of finite positive volume, and matched product-domain competitor/uniqueness contract.

**Output:** R³×T^m extension with energy and dissipation scaled by transverse volume, preserved PDE, trace and singular criterion; competitor exclusion in the justified scope.

**Reject if:** Reject identifying cylindrical product with pure R^(3+m) or inferring arbitrary competitor transverse invariance.

**Planning prerequisites:** M9.4, M9.1.

**Source catalog:** [FD_SEED_R3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean), [FD_R3](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean), [ML_PRODUCT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Prod.lean), [ML_L2](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean), [FD_HIST_R3_ROOT](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Finite transverse-volume cylindrical extension, not pure Rn.

## M97

**M9.7 — FDSN_PREFIX_SINGULAR_FAMILIES**

**Input:** Actual seed, restart s<T*, admissible smooth solenoidal prefix h vanishing on [s,T*) and zero initial trace; support and force uniqueness hypotheses.

**Output:** Infinite family of compensated velocity-force pairs with identical terminal tail and exact force class. Distinct forces where native uniqueness implies that distinct solutions cannot share forcing and data.

**Reject if:** Reject fixed-force nonuniqueness, early-restart invariance, or compact support inferred from rapid decay.

**Planning prerequisites:** M9.1, M9.4.

**Source catalog:** [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean), [FD_FAMILY](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean), [FD_PERIODIC](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean), [FD_R3](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean), [FD_HIST_FAMILY](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean), [FD_HIST_T3_ROOT](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean), [FD_HIST_R3_ROOT](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean).

**Native refinements:** [ML_BUMP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Prefix deformation preserves exact tail, admissibility and distinct-force conditions.

## M98

**M9.8 — FDSN_TRANSVERSE_FLAT_RESIDUAL_LIFT**

**Input:** Pure R^n, n>3; verified R³ seed and all stipulated finite-energy, support, solenoidality and smooth terminal-force requirements.

**Output:** An actual transverse-flat lift with finite energy and smoothly extending forcing, preserving nonextendible core and appropriate competitor exclusion. TFRL_n remains unresolved.

**Reject if:** Reject constant extension with infinite transverse energy or a cutoff whose quadratic, transverse Laplacian or pressure collar is uncontrolled at T*.

**Planning prerequisites:** M9.4.

**Source catalog:** [FD_SEED_R3](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean), [FD_R3](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean), [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [FD_HIST_R3_ROOT](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** OPEN TFRL_n: finite-energy transverse solenoidal lift with force smoothly extending at T*, no naive cutoff argument.

## M101

**M10.1 — FORCED_CRITICAL_DIRECTIONAL_ENERGY**

**Input:** Actual smooth forced NSE; homogeneous critical H,V,V' with calibrated pivot pairing and low-frequency conventions; ν>0. Define rates at u≠0 and use zero convention at u=0.

**Output:** With Y=||u||²_H, Z=||u||²_V, λ=2Re⟨J(u)e,e⟩, ρ=λ₊, σ=(−λ)₊: 2Y'+2νZ−4Re⟨f,u⟩=λY and Y'+νZ/2≤ρY/2+2||f||²_(V')/ν.

**Reject if:** Reject invalid pivot differentiation or silent homogeneous/inhomogeneous identification; verify coefficients and zero state.

**Planning prerequisites:** M4.2.

**Source catalog:** [L_MODES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean), [MB_EH_ALG](../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean), [Q_FOURIER](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean), [MB_SOB](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/LocalSobolevCalculus.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [FD_HIST_ENERGY](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean), [MB_LERAY_SYMBOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LerayMultiplier.lean), [MB_LERAY_SOL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/LeraySolenoidal.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_GNS](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Native critical directional energy and forcing pivot pairing, including zero-state convention.

## M102

**M10.2 — FORCED_INTRINSIC_ACTION_CONTINUATION**

**Input:** M10.1; finite physical horizon, finite ∫ρ and admissible f∈L²V', plus native forced continuation in the same graph/norm class.

**Output:** Bound Y, ∫Z, critical L⁴ norm and residual graph. Apply actual continuation; at a genuine finite singular endpoint with admissible extending force, ∫ρ must diverge.

**Reject if:** Reject scalar Gronwall alone as native continuation or dropping the low-frequency adapter.

**Planning prerequisites:** M10.1, M4.3.

**Source catalog:** [L_CELLS](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean), [MB_CONT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [Q_ADMIT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean), [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [MB_HIST_CONT](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/WeakFouriermanB/StrongContinuation.lean), [MB_DUHAMEL_INT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_GRONWALL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/ODE/Gronwall.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Finite intrinsic action yields native critical continuation under forcing hypotheses.

## M103

**M10.3 — FORCED_UNIT_COMPENSATION_IDENTITY**

**Input:** ρ≥0 locally integrable, A_s(t)=∫_s^tρ, q=e^(−A); for weighted velocity additionally M10.1 and suitable AC calculus.

**Output:** q_s(s)=1, q'=-ρq a.e., q+∫qρ=1. For v=q^(1/4)u the declared weighted identity with ν||v||²_V+(σ/2)||v||²_H and forcing term 2q^(1/4)Re⟨f,v⟩.

**Reject if:** Reject deriving an unweighted velocity bound or using classical differentiation at all points of a merely L¹ rate.

**Planning prerequisites:** M10.1.

**Source catalog:** [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean), [ML_EXP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean), [L_DECAY](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [ML_FTC_PRIMITIVE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean), [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** HV_CONTRACT.

**Remaining interface:** Scalar unit law and weighted energy compactification; not physical velocity regularity.

## M104

**M10.4 — FORCED_TERMINAL_TRACE_ONE**

**Input:** M10.3, measurable normalized e_u away from zero in separable Hilbert H; P_u rank-one orthogonal projection with zero convention; ρ=0 at u=0.

**Output:** Positive trace-class-valued measure Π(B)=∫_B qρP_u dt with countable additivity in trace norm; TrΠ([s,t])=1−q_s(t); terminal mass one iff action infinite. Actual singularity implication additionally M10.2.

**Reject if:** Reject a scalar probability measure or finite-dimensional rank-one trace as sufficient proof of the operator-valued measure; establish the infinite-dimensional trace-norm interface.

**Planning prerequisites:** M10.3.

**Source catalog:** [ML_FTC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean), [ML_EXP](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean), [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [ML_FTC_PRIMITIVE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean), [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean).

**Native refinements:** [ML_HILBERT_SUM](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean), [ML_RANK_ONE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean), [ML_TRACE_FIN](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Trace.lean), [ML_LP_SIMPLE](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean).

**Structural references (not proof inputs):** HV_MEASURE, HV_RESOLVENT.

**Remaining interface:** Rank-one trace-class measure, exact trace and limit; terminal mass one iff infinite action.

## M105

**M10.5 — FORCED_FDSN_TERMINAL_HERGLOTZ_INVARIANCE**

**Input:** M9.7 identical restarted tail, M10.4; s≥0 and finite T*>s; divergent action only for terminal support result. Complexify H for resolvent if needed.

**Output:** Equality of Π_s, resolvent and moments on matched restarts; for Im ζ>0 scalar quadratic-form Herglotz positivity of (t−ζ)⁻¹. Infinite action gives support supremum T* and moment-root limit T*.

**Reject if:** Reject applying scalar transform theorem to operator integration without adapter, wrong Herglotz sign, or invariance before deformation ends.

**Planning prerequisites:** M9.7, M10.4.

**Source catalog:** [FD_FAMILY](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean), [FD_RESIDUAL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean), [HV_RESOLVENT](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean), [HV_MEASURE](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/HausdorffMeasure.lean), [ML_BOCHNER](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [FD_HIST_FAMILY](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean).

**Native refinements:** [ML_HILBERT_SUM](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean), [ML_RESOLVENT](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/ResolventTransform.lean).

**Structural references (not proof inputs):** QQ_HERG, AH_MOMENTS.

**Remaining interface:** Exact restarted-tail invariance; resolvent convention and scalar/trace-class moment support-root adapter.

## M106

**M10.6 — FORCED_CLOSED_CRITICAL_ADMISSION_BUDGET**

**Input:** M4.1/M4.2/M10.1, actual forced Stokes U and modified flow w, source trilinear bounds, θ=1 on [0,r²], κ>0, exact β_U,Θ_U,D as registered.

**Output:** D'≤−κe^Θ||w||²_V and closed budget D(0)≤r² gives forward invariance, θ=1 and exact forced readout through the constructed horizon. All-time requires corresponding modified-flow existence/continuation and integrability.

**Reject if:** Reject turning a conditional budget into a global modified-flow existence proof, excluding equality, or identifying with terminal trace-one or universal regularity threshold.

**Planning prerequisites:** M4.1, M4.2, M10.1.

**Source catalog:** [L_HEAT_BUDGET](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean), [L_RESPONSE](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/CriticalFixedPoint.lean), [L_MODES](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M06/ScalarDecay.lean), [MB_DUHAMEL](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamelOperator.lean), [Q_ADMIT](https://github.com/randogelist/Methlib/blob/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt), [MB_HIST_HEAT_TIME](https://github.com/randogelist/Methboke/blob/5a44e985c15a302110fd91d064431f1183e55857/Material/MethbokeAddon/QuasiFeffermanA/HeatTimeEnergy.lean), [FD_HIST_ENERGY](https://github.com/randogelist/Methboke/blob/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean), [MB_DUHAMEL_INT](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/HeatDuhamel.lean), [ML_FTC_AC](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean).

**Native refinements:** [ML_BESSEL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean), [ML_GRONWALL](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/ODE/Gronwall.lean).

**Structural references (not proof inputs):** None.

**Remaining interface:** Forced Stokes reference and cutoff budget, kappa positivity, closed unit boundary and modified continuation.

## M111

**M11.1 — PC_FINITE_FK_UNIT_ROOT**

**Input:** Optional exact wired finite random-cluster graph, admissible q,d,R; positive partition sum, connectivity sum, continuous crossing of target 1/(R+1).

**Output:** Existence of finite root p_R and exact identity (R+1)C_R=Z_R; preserve source parameter constraints.

**Reject if:** Reject assigning an approximate finite root as p_c or substituting a different event/boundary convention.

**Planning prerequisites:** Independent core / external adapter.

**Source catalog:** [FK_FINITE](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean), [FK_LIMIT](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Finite wired partition and connectivity root identity at stated d,q.

## M112

**M11.2 — PC_SHARPNESS_LIMIT**

**Input:** M11.1; exact FK subcritical decay, supercritical lower bound and monotonicity on chosen wired boxes, with admissible q,d and fixed p.

**Output:** Squeeze p_R between arbitrary sub- and supercritical p to prove p_R→p_c(d,q) under those exact hypotheses.

**Reject if:** Reject deriving sharpness from finite algebra, numerical convergence, or an unverified physical model identification.

**Planning prerequisites:** M11.1.

**Source catalog:** [FK_LIMIT](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** None.

**Remaining interface:** Supply exact physical FK sharpness, monotonicity and supercritical estimates; conditional source not full identification.

## M113

**M11.3 — PC_GGH_STRUCTURAL_UNIT_GATE**

**Input:** Two independently defined positive normalized balances, FK finite root and GGH/FDSN trace/budget, with their own assumptions.

**Output:** Structural comparison of unit-balance architecture only, keeping observables and thresholds distinct; optional package not a dependency of core.

**Reject if:** Reject PDE–FK equivalence, shared physical threshold, or adding M11 as a mandatory premise.

**Planning prerequisites:** M11.1, M10.4.

**Source catalog:** [L_HEAT_BUDGET](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M02/HeatBudgetAdmission.lean), [L_GP](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M04/DualGP.lean), [FK_FINITE](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean), [FK_LIMIT](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean), [R_FORCED](https://github.com/randogelist/attack-on-stokes/blob/9a0976d947cd86f2f6043d57cc26de9c386f2797/endpoints/FORCED_FRONTIER.txt).

**Native refinements:** No additional source in this round.

**Structural references (not proof inputs):** HV_GRAM, HV_MEASURE.

**Remaining interface:** Compare normalized balances only; no PDE–FK equivalence.

## Additional analytical candidates

### M4.2 — Dyadic weighted Fourier-product alternative

n≥2, α=(n−1)/2, s=n/2−1, inhomogeneous dyadic decomposition on T^n or R^n. Establish actual Fourier shell projectors, Parseval, convolution and lattice/volume counting in the calibrated frequency convention.

1. Let a_k=2^{αk}||P_k f||₂ and b_k=2^{αk}||P_k g||₂ for k≥0 with the lowest block a ball. Establish equivalence of the squared ℓ² sums with H^α norm.
2. Low-high interactions: ||P_j f||∞≤C 2^{nj/2}||P_j f||₂; sum j<k−C via Cauchy–Schwarz and geometric sum to bound by C 2^{k/2}||a||₂. The high output weight 2^{sk} cancels 2^{k/2−αk} since α=s+1/2.
3. Comparable high-high inputs k,k' with |k−k'|≤C can produce low output ℓ≤k+C. Use the L¹ product bound and Fourier shell volume/cardinality to get 2^{sℓ}||P_ℓ(f_k g_k')||₂≤C 2^{(n−1)(ℓ−k)} a_k b_k' (constant factors for bounded offsets). The geometric tail in ℓ−k is summable for n≥2. Young's discrete convolution inequality and ℓ² control of a_k b_k' give the desired bound.
4. Combine and extend from Fourier-regularized functions by completeness. Prove all support statements, shell counting, finite overlap, convergence and product identification; then apply divergence and Leray.

**Target:** ||fg||_{H^s}≤C||f||_{H^α}||g||_{H^α} uniformly over truncations, including n=2. This would avoid importing a fractional Leibniz theorem, but is a proposed proof route only.

**Limit:** Mathlib first-order GNS is not this theorem. Need exact dyadic shell bounds and convolution API; do not treat the estimate as already formalized.

### M10.4 — Positive trace via Hilbert-basis factorization

Separable Hilbert H, e(t)=u/||u|| for nonzero u, zero otherwise; finite positive μ(dt)=qρdt with ρ=0 at zero, μ supported where ||e||=1 a.e.

1. For measurable B let K_B:H→L²(μ|B) send x to ⟨e(t),x⟩ (choose consistent complex-linear convention). Bound ||K_B||²≤μ(B), and set Π(B)=K_B* K_B.
2. For a countable Hilbert basis b_j, Tonelli and Parseval give Σ_j⟨b_j,Π(B)b_j⟩=∫_B Σ_j|⟨e,b_j⟩|² dμ=μ(B). This is the finite positive diagonal-sum characterization of positive trace-class operators; prove or import that characterization and basis independence.
3. For disjoint B_i, finite partial sums agree with Π(∪_{i≤N}B_i), and residual Π(∪_{i>N}B_i) is positive with trace μ(tail)→0. After realizing trace class and ||T||₁=Tr T for positive T, this gives countable additivity in trace norm.
4. Apply scalar unit law and monotone terminal limit; keep actual singularity implication separate.

**Target:** Construct actual positive trace-class-valued measure without assuming existence of a trace-norm Bochner-integral API at the outset.

**Limit:** The positive trace-class characterization, basis independence and trace norm are new required interfaces. The finite-dimensional trace source is only a validation comparison, not a proof of them.

## Global acceptance boundary

- Match actual exported Lean name and exact elaborated type to frozen mathematical contract in pinned environment.
- Retain all mathematical hypotheses and confirm native domain, norm, time, trace and support adapters.
- Separate historical work-pass evidence from new bridge verification. Perform authorized Netcup work/final checks only under separately reviewed policy and exact request/source binding.
- Do not infer certified theorem-binary, provider adoption, closure, or publication from this static index.

## Open research boundaries

- AB63 independent ambient Osgood majorant OPEN (EH05 is a conditional equivalence, not proof of AB63).
- TFRL_n pure Euclidean transverse singular lift OPEN.
- M7/M8 alternative terminal conjectures OPEN.
- Methbook and distinct FSDN source identity unresolved. Neither is required as a guessed dependency.

## Additional required construction endpoint — Characterisation of GGH

| Endpoint | Target | Planning prerequisites | Status |
| --- | --- | --- | --- |
| CH01 | [GGH_H12_SIGMA_ZERO_SMALL_INCLUSION](../docs/CHARACTERISATION.md) | Periodic critical M4.1, M4.2, M4.5 | A-Tierable mathematical candidate; native adapters pending, NOT_RUN |

[Machine-readable CH01 dossier](GGH_CHARACTERISATION.json). The original 47 bridge rows are preserved. Total: 48 construction targets, 45 nonoptional and 3 optional. CH01a–c are internal planning slots; no new proof verification.

**Native source references:** extracted module links now resolve to [LeanCutout/](../LeanCutout/README.md). Exact upstream source identities remain in [the cutout manifest](../LeanCutout/MANIFEST.json) and the machine-readable source records; historical audit links remain unchanged. Extracted source is not newly verified.
