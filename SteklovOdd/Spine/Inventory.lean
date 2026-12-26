import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Named dependency checks for the operator and disk arguments.
These commands request signatures in worker diagnostics. They introduce no axioms. -/

-- BX01 and BX03. Compact and finite-dimensional cases are separate.
#check ContinuousLinearMap.norm_eq_iSup_rayleighQuotient
#check ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
#check ContinuousLinearMap.finite_dimensional_eigenspace
#check LinearMap.IsSymmetric.eigenvalues_antitone
#check IsSelfAdjoint.hasEigenvector_of_isMaxOn

-- BX02 and BX03. Harmonic extension and the logarithmic singularity.
#check InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul
#check integral_log_sin_zero_pi_div_two
#check integral_log_sin_zero_pi

-- BX06. Measurable moving cuts.
#check intervalIntegral.continuous_primitive
#check Function.Periodic.intervalIntegral_add_eq
#check Function.Periodic.intervalIntegral_add_zsmul_eq

-- BX01 and BX07. Circle Fourier analysis and Parseval.
#check fourierCoeff_eq_intervalIntegral
#check fourierCoeff_liftIco_eq
#check fourier_add
#check orthonormal_fourier
#check hasSum_fourier_series_L2
#check tsum_sq_fourierCoeff
#check tsum_sq_fourierCoeffOn
