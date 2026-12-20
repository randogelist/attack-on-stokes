import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05DiskEstimate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# WX-05. Growth criteria for the disk identity

Subquadratic log modulus on all sufficiently large circles is sufficient.
The two special cases cover the estimates used in §§4 and 6.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter Metric TheEndOfRH
open scoped Topology

namespace Completion

variable {H : StripLFamily} {m : H.Object} (C : Completion H m)

theorem growth_of_majorant (L : ℝ → ℝ)
    (hl : Tendsto (fun R => L R / R^2) atTop (𝓝 0))
    (hb : ∀ᶠ R in atTop, 0 ≤ L R ∧
      ∀ z ∈ sphere ((1 : ℂ)/2) R, ‖C.J z‖ ≤ Real.exp (L R)) : C.CircleGrowth := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ⟨fun n => n, fun n => L n, ht, hl.comp ht, ht.eventually hb⟩

theorem growth_of_log {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ᶠ R : ℝ in atTop, ∀ z ∈ sphere ((1 : ℂ)/2) R,
      ‖C.J z‖ ≤ Real.exp (K * R * Real.log (2*R))) : C.CircleGrowth := by
  apply C.growth_of_majorant (fun R => K * R * Real.log (2*R))
  · have h₂ : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h₂).const_mul (2*K)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change 2*K * (Real.log (2*R) / (2*R)) = _
    field_simp <;> ring
  · filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with R hR hr
    exact ⟨mul_nonneg (mul_nonneg hk (by linarith)) (Real.log_nonneg (by linarith)), hR⟩

theorem growth_of_power {K p : ℝ} (hk : 0 ≤ K) (hp : p < 2)
    (hb : ∀ᶠ R : ℝ in atTop, ∀ z ∈ sphere ((1 : ℂ)/2) R,
      ‖C.J z‖ ≤ Real.exp (K * R^p)) : C.CircleGrowth := by
  apply C.growth_of_majorant (fun R => K * R^p)
  · have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul K
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have he : -(2-p) = p - ((2 : ℕ) : ℝ) := by norm_num <;> ring
    rw [he, Real.rpow_sub_natCast hR.ne', mul_div_assoc]
  · filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with R hR hr
    exact ⟨mul_nonneg hk (Real.rpow_nonneg hr.le p), hR⟩

theorem full_hasSum (h : C.CircleGrowth) (j : ℕ) :
    HasSum (fullTerm H m j) (C.full j) :=
  (exhausts_iff (fullTerm_nonneg H m j)).mp (C.exhausts (C.diskLimit_of_growth h) j)

theorem full_unique (D : Completion H m) (hc : C.DiskLimit) (hd : D.DiskLimit) (j : ℕ) :
    C.full j = D.full j := by
  have h := (exhausts_iff (fullTerm_nonneg H m j)).mp (C.exhausts hc j)
  exact h.unique ((exhausts_iff (fullTerm_nonneg H m j)).mp (D.exhausts hd j))

end Completion

end Secondgen.Admission.OddURH.WX05

end
