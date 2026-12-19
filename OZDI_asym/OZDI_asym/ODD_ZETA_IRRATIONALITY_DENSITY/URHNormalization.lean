import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSeriesTail

/-!
# Removing the Dirichlet series from the full logarithmic derivative

The factorization is only used near sufficiently large real arguments.
The coefficient of index one is normalized to one. The remaining factor
can include gamma, conductor and pole-clearing terms.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly.PLSIAxiomatic
open scoped Topology

structure Factorization (D : PoissonLelong.Datum) where
  factor : ℂ → ℂ
  coeff : ℕ → ℂ
  one : coeff 1 = 1
  converges : ∃ s : ℂ, LSeriesSummable coeff s
  large : ∀ᶠ j in atTop, DifferentiableAt ℂ factor (oddAnchor j : ℂ) ∧
    D.F =ᶠ[𝓝 (oddAnchor j : ℂ)] fun z => factor z * LSeries coeff (z + 1/2)

def factorTerm (f : ℂ → ℂ) (j : ℕ) : ℝ :=
  (logDeriv f (oddAnchor j : ℂ)).re

theorem Factorization.approx {D : PoissonLelong.Datum} (A : Factorization D)
    (dec : ∀ j, ResolventDecomposition D (oddAnchor j)) :
    Tendsto (fun j => oddAnchor j *
      (fullResolvent D (oddAnchor j) - factorTerm A.factor j)) atTop (𝓝 0) := by
  obtain ⟨s,hs⟩ := A.converges
  have ht := odd_log_derivative_tendsto hs A.one
  have hr := (Complex.continuous_re.tendsto 0).comp ht
  rw [Complex.zero_re] at hr
  refine hr.congr' ?_
  filter_upwards [A.large, oddAnchor_grows.eventually (eventually_gt_atTop s.re)]
    with j hj hjs
  let z := (oddAnchor j : ℂ)
  have hc : LSeries.abscissaOfAbsConv A.coeff < (z + 1/2).re := by
    refine hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    simp [z]
    linarith
  have hd : DifferentiableAt ℂ (fun w : ℂ => LSeries A.coeff (w + 1/2)) z :=
    differentiableAt_comp_add_const.mpr (LSeries_hasDerivAt hc).differentiableAt
  have hn : A.factor z * LSeries A.coeff (z + 1/2) ≠ 0 := by
    rw [← show D.F z = A.factor z * LSeries A.coeff (z + 1/2) from hj.2.self_of_nhds]
    exact (dec j).anchor_nonzero
  have hlog : logDeriv D.F z = logDeriv A.factor z +
      deriv (LSeries A.coeff) (z + 1/2) / LSeries A.coeff (z + 1/2) := by
    rw [(logDeriv_congr_nhds hj.2).self_of_nhds,
      logDeriv_mul (f := A.factor) (g := fun w : ℂ => LSeries A.coeff (w + 1/2)) z
        (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) hj.1 hd]
    rw [logDeriv_apply (fun w : ℂ => LSeries A.coeff (w + 1/2)), deriv_comp_add_const]
  change ((oddAnchor j : ℂ) *
    (deriv (LSeries A.coeff) (z + 1/2) / LSeries A.coeff (z + 1/2))).re =
      oddAnchor j * ((logDeriv D.F z).re - (logDeriv A.factor z).re)
  rw [hlog, Complex.add_re, add_sub_cancel_left, Complex.re_ofReal_mul]

#print axioms odd_log_derivative_tendsto
#print axioms Factorization.approx

end Secondgen.Admission.OddURH

end
