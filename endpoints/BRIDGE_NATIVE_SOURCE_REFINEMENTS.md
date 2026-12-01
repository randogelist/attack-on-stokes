# Native source refinements — round 10

Static additive supplement to [47 bridge dossiers](BRIDGE_DETAIL_INDEX.md). No source adoption or verification.

**12 sources · 34 source headers · 20 bridges refined.**

## ML_BESSEL

[Mathlib/Analysis/Distribution/Sobolev.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean) — Actual Euclidean Bessel potential and L² membership/derivative interfaces. The source convention (1+|xi|²) corresponds to I−Δ/(2π)²; GGH uses the physical Stokes eigenvalue, so an explicit norm/weight calibration is needed. The bounded multiplier theorem has temperate-growth assumptions and does not automatically cover the Leray symbol at zero.

Bridges: M4.1, M4.2, M4.5, M3.1, M5.1, M5.2, EH03, M10.1, M10.2, M10.6.

- [`TemperedDistribution.besselPotential`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L71-L71)
- [`TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L218-L220)
- [`TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L281-L283)
- [`TemperedDistribution.MemSobolev.mono`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L298-L299)
- [`TemperedDistribution.MemSobolev.lineDerivOp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L316-L317)
- [`TemperedDistribution.MemSobolev.laplacian`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/Sobolev.lean#L344-L345)

## ML_GNS

[Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean) — Integer first-derivative Sobolev inequality for compactly supported C¹ functions with its exponent, dimension and measure hypotheses. Not the fractional endpoint H^((n−1)/2) product estimate; that requires separate construction or a matched theorem.

Bridges: M4.2, M5.1, M10.1.

- [`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean#L469-L473)
- [`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean#L600-L604)

## ML_IFT

[Mathlib/Analysis/Calculus/ImplicitContDiff.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean) — Actual Banach-space local implicit solution and derivative. Apply to F(u)−Ea, with invertible partial derivative in u. Compatibility of safe Sobolev levels, projective-limit smoothness and native solution readout remain separate.

Bridges: M4.3, M5.2, M6.3, EH01.

- [`ContDiffAt.implicitFunction_apply_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L66-L68)
- [`ContDiffAt.eventually_apply_implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L72-L74)
- [`ContDiffAt.eventually_apply_eq_iff_implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L77-L79)
- [`ContDiffAt.hasStrictFDerivAt_implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L82-L85)
- [`ContDiffAt.contDiffAt_implicitFunction`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L90-L92)

## ML_HILBERT_SUM

[Mathlib/Analysis/InnerProductSpace/l2Space.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean) — Actual Hilbert-basis expansion and Parseval-type sum; use for weighted coefficient completion and positive trace via summing diagonal elements. Establish complete Hilbert instances and countable basis where needed.

Bridges: M4.1, M4.2, M6.1, M6.2, EH03, M10.4, M10.5.

- [`IsHilbertSum.linearIsometryEquiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L299-L299)
- [`HilbertBasis.hasSum_repr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L446-L447)
- [`HilbertBasis.hasSum_inner_mul_inner`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L462-L463)
- [`HilbertBasis.finite_spans_dense`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L525-L526)

## ML_RANK_ONE

[Mathlib/Analysis/InnerProductSpace/LinearMap.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean) — Bounded rank-one map algebra, not the trace-class norm. For unit e, rankOne e e is the orthogonal projection (self-adjointness separately).

Bridges: EH01, EH02, M10.4.

- [`InnerProductSpace.rankOne_def'`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L312-L312)
- [`InnerProductSpace.isIdempotentElem_rankOne_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L332-L333)
- [`InnerProductSpace.inner_right_rankOne_apply`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L348-L349)

## ML_TRACE_FIN

[Mathlib/Analysis/InnerProductSpace/Trace.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Trace.lean) — Finite-dimensional linear-map trace; source section assumes finite-dimensional E. Not an infinite-dimensional trace-class theorem. Finite-section validation only.

Bridges: M10.4.

- [`InnerProductSpace.trace_rankOne`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Trace.lean#L50-L51)

## ML_RESOLVENT

[Mathlib/MeasureTheory/Measure/ResolventTransform.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/ResolventTransform.lean) — Scalar finite-measure resolvent with (x−z)⁻¹ convention, useful for the scalar trace measure and each positive quadratic-form measure. Operator-valued integration/analyticity and moment reconstruction are separate.

Bridges: M10.5.

- [`MeasureTheory.resolventTransform`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/ResolventTransform.lean#L104-L104)
- [`MeasureTheory.resolventTransform_apply`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/ResolventTransform.lean#L110-L111)
- [`MeasureTheory.analyticOn_resolventTransform`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/ResolventTransform.lean#L174-L175)

## ML_LP_SIMPLE

[Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean) — Dense simple functions in Lp for p finite, including Hilbert-valued Bochner forcing. Smooth projected approximations require extra temporal/spatial adapters.

Bridges: M4.1, M4.5, M6.1, M10.4.

- [`MeasureTheory.Lp.simpleFunc.isDenseEmbedding`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L649-L650)
- [`MeasureTheory.Lp.simpleFunc.denseRange`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L671-L672)

## ML_CONT_APPROX

[Mathlib/MeasureTheory/Function/ContinuousMapDense.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean) — Compactly supported continuous approximations with locally compact regular measure hypotheses, and bounded/compact-domain continuous approximations with finiteness hypotheses. Smooth density is an additional step.

Bridges: M4.5, M6.1.

- [`MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L135-L138)
- [`BoundedContinuousFunction.toLp_denseRange`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L349-L350)
- [`ContinuousMap.toLp_denseRange`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L361-L362)

## ML_BUMP

[Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean) — Actual compactly supported smooth bump in neighborhood of prescribed point, values in [0,1] and value one at center. Useful for all-dimensional witnesses and prefix deformations.

Bridges: M9.3, M9.7.

- [`exists_contDiff_tsupport_subset`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean#L45-L47)

## ML_SMOOTH_APPROX

[Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean) — Smooth approximation on finite-dimensional real domain with Banach-valued functions. Compact-convergence/uniform approximation does not itself imply weighted Bochner L² density on unbounded domains.

Bridges: M4.5, M6.1, M6.3.

- [`UniformContinuous.exists_contDiff_dist_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean#L48-L49)
- [`ContinuousMap.dense_setOfPred_contDiff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Calculus/BumpFunction/SmoothApprox.lean#L55-L55)

## ML_GRONWALL

[Mathlib/Analysis/ODE/Gronwall.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/ODE/Gronwall.lean) — Constant-coefficient Gronwall support. M10 variable coefficient requires separate integrating-factor/AC calculus; do not identify the two statements.

Bridges: M10.2, M10.6.

- [`le_gronwallBound_of_liminf_deriv_right_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/ODE/Gronwall.lean#L112-L116)
- [`norm_le_gronwallBound_of_norm_deriv_right_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/ODE/Gronwall.lean#L134-L137)

[Machine-readable supplement](BRIDGE_NATIVE_SOURCE_REFINEMENTS.json)
