import Spine.ScaleEnergy
import Spine.ScaleProfile
import Spine.BandContinuity

/-! The finite weights lie below the sharp odd weights. Every fixed
finite trial recovers its sharp energy with arbitrarily small relative loss. -/

namespace SteklovOdd

open Set Filter OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem scaleProfile_le_oddCosRecip {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    scaleProfile N t ≤ oddCosRecip t := by
  obtain ⟨c, hc, he, _⟩ := (scaleFeature_model hN).maximizer ht
  obtain ⟨a, hs, ha⟩ := exists_band_extension
    (fun i : Fin N => c i * Real.sqrt (2 * scaleWeight N i.val))
  have hm := scaleFeature_mass ht c hs (fun i => congrFun ha i)
  have hE := scaleFeature_energy_le c hs (fun i => congrFun ha i)
  rw [hc, one_pow, mul_one] at hE
  unfold scaleProfile
  rw [← he, featureTrial, hm, div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
  exact (mass_le_oddCosRecip ht a).trans
    (mul_le_mul_of_nonneg_left hE (oddCosRecip_bounds ht).1.le)

theorem eventually_trial_le_scaleProfile {t : ℝ} (ht : t ∈ Ioo 0 1) (a : ℕ →₀ ℝ)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ N : ℕ in atTop, r * bandRatio t a ≤ scaleProfile N t := by
  filter_upwards [eventually_gt_atTop 0, eventually_scaleFeature_energy a hr hr1]
    with N hN h
  obtain ⟨c, hs, ha, hE⟩ := h
  have hp := scaleProfile_pos hN ht
  have htrial := (scaleFeature_model hN).trial_le ht c
  rw [featureTrial, scaleFeature_mass ht c hs ha,
    div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)] at htrial
  change _ ≤ scaleProfile N t * ‖c‖ ^ 2 * (4 * Real.pi) at htrial
  rw [mul_comm, ← le_div_iff₀ hr]
  apply bandRatio_le (div_nonneg hp.le hr.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  calc
    _ ≤ scaleProfile N t * ‖c‖ ^ 2 * (4 * Real.pi) * r :=
      mul_le_mul_of_nonneg_right htrial hr.le
    _ = scaleProfile N t * (r * (4 * Real.pi * ‖c‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE hp.le

theorem tendsto_scaleProfile {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Tendsto (fun N => scaleProfile N t) atTop (nhds (oddCosRecip t)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro z hz
    have hz' := max_lt hz (oddCosRecip_bounds ht).1
    obtain ⟨M, hM⟩ := ((tendsto_order.mp (tendsto_bandProfile ht)).1 _ hz').exists
    obtain ⟨q, ⟨a, _, rfl⟩, hq⟩ := exists_lt_of_lt_csSup (bandValues_nonempty M t) hM
    have hq0 : 0 < bandRatio t a := (le_max_right z 0).trans_lt hq
    have hlt : max z 0 / bandRatio t a < 1 := (div_lt_iff₀ hq0).mpr (by rwa [one_mul])
    obtain ⟨r, hr, hr1⟩ := exists_between hlt
    have hr0 := (div_nonneg (le_max_right z 0) hq0.le).trans_lt hr
    filter_upwards [eventually_trial_le_scaleProfile ht a hr0 hr1] with N hN
    exact ((le_max_left z 0).trans_lt ((div_lt_iff₀ hq0).mp hr)).trans_le hN
  · intro z hz
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (scaleProfile_le_oddCosRecip hN ht).trans_lt hz

end SteklovOdd
