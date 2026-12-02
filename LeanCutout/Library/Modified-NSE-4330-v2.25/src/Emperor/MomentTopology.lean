import Emperor.Homeo
import Emperor.Topology

/-! The native weighted absolute moments detect convergence of arbitrary arithmetic nets. -/

set_option autoImplicit false
open Filter SingularClosure
open scoped ENNReal BigOperators Topology

namespace Emperor

noncomputable section

/-- A fourth-order loss suffices to bound each absolute component moment by a Sobolev norm. -/
theorem weightedMoment_le_sobolevNorm (m : ℕ) (i : Fin 3) (c : TorusSobolev (m + 4)) :
    moment m i c.val ≤ ‖c‖ * ∑' k : Freq, (weight k)⁻¹ ^ 4 := by
  have hw (k : Freq) : weight k ^ m * ‖c.val k i‖ ≤ ‖c‖ * (weight k)⁻¹ ^ 4 := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (torusSobolevWeight_pos k) 4)).2
    calc
      _ = weight k ^ (m + 4) * ‖c.val k i‖ := by rw [pow_add]; ring
      _ = ‖sobolevWeightedCoeff (m + 4) c.val (k, i)‖ :=
        (sobolevWeightedCoeff_norm_eq (m + 4) c.val (k, i)).symm
      _ ≤ ‖torusSobolevRepr (m + 4) c‖ := lp.norm_apply_le_norm
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (torusSobolevRepr (m + 4) c) (k, i)
      _ = ‖c‖ := (torusSobolevRepr (m + 4)).norm_map c
  have hmaj := summable_torusSobolevWeight_inv_four.mul_left ‖c‖
  have hs : Summable (fun k : Freq => weight k ^ m * ‖c.val k i‖) :=
    Summable.of_nonneg_of_le (fun k =>
      mul_nonneg (pow_nonneg (torusSobolevWeight_pos k).le m) (norm_nonneg _)) hw hmaj
  exact (hs.tsum_le_tsum hw hmaj).trans_eq tsum_mul_left

theorem arithmeticRapid_sub_fourier (b d : ArithmeticField) :
    Rapid (toFourier b.val - toFourier d.val) := by
  intro m i
  have hb := (fromArithmetic b).property.1 m i
  have hd := (fromArithmetic d).property.1 m i
  apply Summable.of_nonneg_of_le (fun k =>
    mul_nonneg (pow_nonneg (torusSobolevWeight_pos k).le m) (norm_nonneg _)) _ (hb.add hd)
  intro k
  change weight k ^ m * ‖toFourier b.val k i - toFourier d.val k i‖ ≤
    weight k ^ m * ‖toFourier b.val k i‖ + weight k ^ m * ‖toFourier d.val k i‖
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (torusSobolevWeight_pos k).le m)

theorem arithmeticRapid_sub (b d : ArithmeticField) : ArithmeticRapid (b.val - d.val) := by
  have h := (arithmeticRapid_iff (toFourier b.val - toFourier d.val)).mpr
    (arithmeticRapid_sub_fourier b d)
  simpa only [toArithmetic_sub, toArithmetic_toFourier] using h

private theorem arithmeticMoment_sub_pullback (b d : ArithmeticField) (m : ℕ) (i : Fin 3) :
    arithmeticMoment m i (b.val - d.val) = moment m i (toFourier b.val - toFourier d.val) := by
  simpa only [toArithmetic_sub, toArithmetic_toFourier] using
    (arithmeticMoment_toArithmetic m i (toFourier b.val - toFourier d.val))

/-- The order `m` Sobolev distance is bounded by the three absolute moment distances. -/
theorem arithmeticLevel_dist_le_moments (b d : ArithmeticField) (m : ℕ) :
    ‖arithmeticLevels b m - arithmeticLevels d m‖ ≤
      ∑ i : Fin 3, arithmeticMoment m i (b.val - d.val) := by
  simp only [arithmeticMoment_sub_pullback]
  exact sobolevNorm_le_weightedMoments m (arithmeticLevels b m - arithmeticLevels d m)
    (arithmeticRapid_sub_fourier b d m)

/-- Conversely each component moment distance is controlled by one higher Sobolev level. -/
theorem arithmeticMoment_le_level_dist (b d : ArithmeticField) (m : ℕ) (i : Fin 3) :
    arithmeticMoment m i (b.val - d.val) ≤
      ‖arithmeticLevels b (m + 4) - arithmeticLevels d (m + 4)‖ *
        ∑' k : Freq, (weight k)⁻¹ ^ 4 := by
  rw [arithmeticMoment_sub_pullback]
  exact weightedMoment_le_sobolevNorm m i (arithmeticLevels b (m + 4) - arithmeticLevels d (m + 4))

/-- The independent Sobolev topology on the arithmetic side has precisely the nets for
which every weighted absolute moment of the arithmetic difference tends to zero. -/
theorem arithmetic_tendsto_iff_weightedMoments {ι : Type*} (l : Filter ι)
    (u : ι → ArithmeticField) (d : ArithmeticField) :
    Tendsto u l (𝓝 d) ↔ ArithmeticMomentConverges l (fun x => (u x).val) d.val := by
  have hi : Topology.IsInducing arithmeticLevels := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  constructor
  · intro h m i
    have hnorm : Tendsto (fun x => ‖arithmeticLevels (u x) (m + 4) - arithmeticLevels d (m + 4)‖)
        l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp (h (m + 4))
    apply squeeze_zero (fun x => tsum_nonneg (fun g =>
      mul_nonneg (pow_nonneg (torusSobolevWeight_pos (valuation g)).le m) (norm_nonneg _)))
      (fun x => arithmeticMoment_le_level_dist (u x) d m i)
    simpa only [zero_mul] using hnorm.mul_const (∑' k : Freq, (weight k)⁻¹ ^ 4)
  · intro h m
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun x => norm_nonneg _) (fun x => arithmeticLevel_dist_le_moments (u x) d m)
    have hsum : Tendsto (fun x => ∑ i : Fin 3, arithmeticMoment m i ((u x).val - d.val))
        l (𝓝 (∑ _i : Fin 3, (0 : ℝ))) := tendsto_finsetSum _ (fun i _ => h m i)
    simpa only [Finset.sum_const_zero] using hsum

end
end Emperor
