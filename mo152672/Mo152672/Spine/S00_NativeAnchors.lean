import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# S00 — native analytic anchors for mo-152672

This is a declaration-only API inventory against the package's pinned
Lean 4.33 / NativeMathlib433 foundation. The checks intentionally test
availability and elaboration of the exact anchor declarations; they do not
assert the local Sobolev approximation theorem.
-/

open MeasureTheory

#check MeasureTheory.MemLp.exist_eLpNorm_sub_le
#check Continuous.compMeasurePreservingLp
#check HasCompactSupport.hasFDerivAt_convolution_right
#check HasCompactSupport.contDiff_convolution_right
#check exists_contDiff_tsupport_subset
#check IsOpen.exists_contDiff_support_eq
