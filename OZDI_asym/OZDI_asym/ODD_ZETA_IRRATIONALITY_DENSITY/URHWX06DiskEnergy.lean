import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXI06Transfer
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# WX-06. Sparse energy and zeros of the holomorphic continuation

A zero obstructs a geometric bound for the logarithmic Taylor coefficients.
Conversely, on a zero-free disk Cauchy's estimate applies to the logarithmic
derivative on each smaller circle. The bound may depend on the circle.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.GrandRHTaylorObstruction LanglandsAssembly.GrandRHPoleRegularization

/-- Take the Cauchy radius to be the reciprocal of the requested base. -/
theorem subexponential_logarithmicTaylor_of_disk_nonzero {F : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hn : ∀ w : ℂ, ‖w‖ < 1 → F w ≠ 0) :
    Subexponential (logarithmicTaylor F) := by
  let G : ℂ → ℂ := fun w => deriv F w / F w
  have hg : AnalyticOnNhd ℂ G (Metric.ball 0 1) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    exact (ha w hw).deriv.div (ha w hw) (hn w hw')
  intro b hb
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hr : 0 < b⁻¹ := inv_pos.mpr hb₀
  have hr₁ : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hb₀, one_mul]
    exact hb
  have inc : Metric.closedBall (0 : ℂ) b⁻¹ ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr₁
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) b⁻¹).exists_bound_of_continuousOn
    (hg.differentiableOn.continuousOn.mono inc)
  have hc : 0 ≤ C := (norm_nonneg (G 0)).trans (hC 0 (Metric.mem_closedBall_self hr.le))
  refine ⟨C, hc, ?_⟩
  intro k
  have hder : ‖iteratedDeriv k G (0 : ℂ)‖ ≤ (k.factorial : ℝ) * C / (b⁻¹)^k :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
      (hg.differentiableOn.diffContOnCl_ball inc)
      (fun z hz => hC z (Metric.sphere_subset_closedBall hz))
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  change ‖iteratedDeriv k G (0 : ℂ) / (k.factorial : ℂ)‖ ≤ C * b ^ k
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hk]
  refine hder.trans_eq ?_
  rw [inv_pow, div_inv_eq_mul]
  ring

/-- The disk test concerns the continued function, including its values
at removed singularities. The arithmetic coefficients use only its germ. -/
theorem sparseEnergy_iff_disk_nonzero {S : AutomorphicData}
    (P : PrimeCayleyContinuationInputs S) (d : S.Datum) :
    SparseEnergy (finitePrimeLaguerre S d) ↔
      ∀ w : ℂ, ‖w‖ < 1 → P.continuation.regularized d w ≠ 0 := by
  have eq : logarithmicTaylor (P.continuation.regularized d) = taylorCoefficient S d :=
    funext (continuation_taylor_eq S P.continuation d)
  rw [sparseEnergy_iff_taylor P.exponentialTail d, ← eq]
  constructor
  · intro h w hw hz
    obtain ⟨b, hb, hbad⟩ := logarithmicTaylor_obstruction_of_diskZero _
      (P.continuation.analytic d) (P.continuation.centerNonzero d) w hw hz
    obtain ⟨C, hc, hbound⟩ := h b hb
    obtain ⟨k, hk⟩ := hbad C hc
    exact hk.not_ge (hbound k)
  · exact subexponential_logarithmicTaylor_of_disk_nonzero (P.continuation.analytic d)

end Secondgen.Admission.OddURH.WX06

end
