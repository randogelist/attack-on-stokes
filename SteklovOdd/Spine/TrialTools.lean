import Spine.TrialBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.MeasureTheory.Function.Jacobian

/-! Further native prerequisites for positive mass, eigenpair variation,
conformal transport and unique continuation. -/

#check Real.sSup_nonneg
#check Real.sInf_nonneg
#check IsCompact.bddAbove_image
#check isCompact_sphere
#check MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
#check AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure
#check hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
#check InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
