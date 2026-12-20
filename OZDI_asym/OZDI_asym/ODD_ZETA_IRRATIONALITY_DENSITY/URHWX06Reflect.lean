import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Mellin
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # WX-06. Reflection of analytic functions on the unit disk -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open LanglandsAssembly.GrandRHArithmeticSkeleton
open scoped ComplexConjugate

def reflected (F : ℂ → ℂ) (z : ℂ) : ℂ := conj (F (conj z))

private theorem conj_mem_disk {z : ℂ} (h : z ∈ Metric.ball (0 : ℂ) 1) :
    conj z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using h

theorem reflected_analytic {F : ℂ → ℂ} (h : AnalyticOnNhd ℂ F (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (reflected F) (Metric.ball 0 1) := by
  suffices hd : DifferentiableOn ℂ (reflected F) (Metric.ball 0 1) from
    hd.analyticOnNhd Metric.isOpen_ball
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (conj ∘ F ∘ conj) z
  exact differentiableAt_conj_conj_iff.mpr (h (conj z) (conj_mem_disk hz)).differentiableAt

theorem deriv_reflected {F : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ F (conj z)) :
    deriv (reflected F) z = conj (deriv F (conj z)) := by
  have hd := h.hasDerivAt.conj_conj
  rw [starRingEnd_self_apply] at hd
  exact hd.deriv

theorem reflected_cayley : reflected primeCayley = primeCayley := by
  funext z
  simp [reflected, primeCayley, map_div₀, map_ofNat]

theorem reflected_cayley_deriv {z : ℂ} (h : z ∈ Metric.ball (0 : ℂ) 1) :
    conj (deriv primeCayley (conj z)) = deriv primeCayley z := by
  have hd := (analytic_cayley_disk (conj z) (conj_mem_disk h)).differentiableAt
  rw [← deriv_reflected hd, reflected_cayley]

#print axioms reflected_analytic
#print axioms deriv_reflected
#print axioms reflected_cayley
#print axioms reflected_cayley_deriv

end Secondgen.Admission.OddURH.WX06

end
