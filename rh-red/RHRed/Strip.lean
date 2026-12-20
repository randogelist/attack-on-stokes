import Mathlib

/-! A bounded function on the one strip used by the quadratic twist argument.
    Two proofs of the same boundary principle allow a direct comparison. -/

namespace RHRed.Strip
open Complex Set Filter Topology

def Boundary : Prop :=
  ∀ {g : ℂ → ℂ} {a : ℝ} {z : ℂ}, 0 < a → z.re ∈ Ioo (1/2 : ℝ) 2 →
    DiffContOnCl ℂ g (re ⁻¹' Ioo (1/2) 2) →
    (∃ B : ℝ, ∀ w : ℂ, w.re ∈ Icc (1/2 : ℝ) 2 → ‖g w‖ ≤ B) →
    (∀ w : ℂ, w.re = 1/2 → ‖g w‖ ≤ a) →
    (∀ w : ℂ, w.re = 2 → ‖g w‖ ≤ a) → ‖g z‖ ≤ a

theorem vertical : Boundary := by
  rintro g a z _ hz hg ⟨B,hB⟩ hl hr
  refine PhragmenLindelof.vertical_strip hg ⟨0, div_pos Real.pi_pos (by norm_num), 0,
    Asymptotics.IsBigO.of_bound B ?_⟩ hl hr hz.1.le hz.2.le
  refine eventually_inf_principal.2 <| Eventually.of_forall fun w hw => ?_
  simpa only [zero_mul, Real.exp_zero, norm_one, mul_one] using
    hB w ⟨hw.1.le, hw.2.le⟩

/-- Damping by (1 + δ w)⁻¹ keeps both edge bounds and makes the circular
    part of the boundary harmless. Let δ decrease to zero at the end. -/
theorem finite : Boundary := by
  rintro g a z ha hz hg ⟨B,hB⟩ hl hr
  let S := re ⁻¹' Ioo (1/2 : ℝ) 2
  have hc : closure S = re ⁻¹' Icc (1/2 : ℝ) 2 := by
    unfold S
    rw [closure_preimage_re, closure_Ioo (by norm_num : (1/2 : ℝ) ≠ 2)]
  have lim : Tendsto (fun δ : ℝ => ‖g z / (1 + (δ : ℂ) * z)‖) (𝓝[>] 0) (𝓝 ‖g z‖) := by
    have h : ContinuousAt (fun δ : ℝ => ‖g z / (1 + (δ : ℂ) * z)‖) 0 :=
      ((continuousAt_const (y := g z)).div
        (show ContinuousAt (fun t : ℝ => 1 + (t : ℂ) * z) 0 by fun_prop) (by simp)).norm
    simpa using h.continuousWithinAt (s := Ioi 0) |>.tendsto
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  let d (w : ℂ) := 1 + (δ : ℂ) * w
  have hnorm (w : ℂ) (hw : w ∈ closure S) : 1 ≤ ‖d w‖ := by
    rw [hc] at hw
    have hw0 : 0 ≤ w.re := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hw.1
    apply le_trans _ (re_le_norm _)
    simpa only [d, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using le_add_of_nonneg_right
      (a := (1 : ℝ)) (mul_nonneg hδ.le hw0)
  have dn (w : ℂ) (hw : w ∈ closure S) : d w ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hnorm w hw))
  let R := max (‖z‖ + 1) ((B / a + 1) / δ)
  let U := S ∩ Metric.ball (0 : ℂ) R
  have hd : DiffContOnCl ℂ (fun w => g w / d w) S :=
    ⟨hg.1.div (by unfold d; fun_prop) (fun w hw => dn w (subset_closure hw)),
     hg.2.div (by unfold d; fun_prop) dn⟩
  have hzU : z ∈ U := ⟨hz, Metric.mem_ball.mpr (by
    rw [dist_zero_right]; exact (lt_add_one _).trans_le (le_max_left ..))⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball.subset (show U ⊆ Metric.ball (0 : ℂ) R from inter_subset_right))
    (hd.mono inter_subset_left) ?_ (subset_closure hzU)
  intro w hw
  have hwS : w ∈ closure S := closure_mono (show U ⊆ S from inter_subset_left) hw.1
  have hw' := hwS
  rw [hc] at hw'
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hnorm w hwS))]
  have hedge : a ≤ a * ‖d w‖ := le_mul_of_one_le_right ha.le (hnorm w hwS)
  obtain he | lo := hw'.1.eq_or_lt
  · exact (hl w he.symm).trans hedge
  obtain he | hi := hw'.2.eq_or_lt
  · exact (hr w he).trans hedge
  have hR : R ≤ ‖w‖ := by
    by_contra! h
    apply hw.2
    have hu : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter Metric.isOpen_ball
    rw [hu.interior_eq]
    exact ⟨⟨lo, hi⟩, Metric.mem_ball.mpr (by rwa [dist_zero_right])⟩
  refine (hB w hw').trans ?_
  rw [mul_comm, ← div_le_iff₀ ha]
  have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hR)
  have e : ‖(δ : ℂ) * w‖ ≤ ‖d w‖ + 1 := by
    simpa only [d, add_sub_cancel_left, norm_one] using norm_sub_le (d w) 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_comm] at e
  exact le_of_add_le_add_right (h.trans e)

end RHRed.Strip
