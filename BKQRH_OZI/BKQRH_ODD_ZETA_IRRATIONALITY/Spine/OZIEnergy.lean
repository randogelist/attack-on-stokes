import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZICore

/-!
# OZI energy and individual Fourier modes

The geometric weights are positive and have total mass one. At each of
the two summation levels this gives both a summable majorant and a bound
on each individual term by the whole sum.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

private theorem ozi_weight_pos (i : ℕ) : 0 < oziWeight i := by
  unfold oziWeight
  positivity

private theorem ozi_weight_total : HasSum oziWeight 1 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_right (1 / 2 : ℝ)
  unfold oziWeight
  simpa only [pow_succ, show (1 - 1 / 2 : ℝ)⁻¹ * (1 / 2) = 1 by norm_num] using hg

private theorem ozi_weighted_summable {f : ℕ → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun i => oziWeight i * f i) :=
  ozi_weight_total.summable.of_nonneg_of_le
    (fun i => mul_nonneg (ozi_weight_pos i).le (hf i).1)
    (fun i => mul_le_of_le_one_right (ozi_weight_pos i).le (hf i).2)

private theorem ozi_weighted_mem {f : ℕ → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    (∑' i, oziWeight i * f i) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun i => mul_nonneg (ozi_weight_pos i).le (hf i).1
  · have hle : ∀ i, oziWeight i * f i ≤ oziWeight i :=
      fun i => mul_le_of_le_one_right (ozi_weight_pos i).le (hf i).2
    exact ((ozi_weighted_summable hf).tsum_le_tsum hle
      ozi_weight_total.summable).trans_eq ozi_weight_total.tsum_eq

/-- Tannery's theorem gives the reverse implication. In the forward
direction, positivity allows one fixed coordinate to be isolated. -/
private theorem ozi_weighted_zero_iff (f : ℕ → ℕ → ℝ)
    (hf : ∀ X i, f X i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun X => ∑' i, oziWeight i * f X i) atTop (𝓝 0) ↔
      ∀ i, Tendsto (fun X => f X i) atTop (𝓝 0) := by
  constructor
  · intro h i
    have hup : Tendsto (fun X => (∑' j, oziWeight j * f X j) / oziWeight i)
        atTop (𝓝 0) := by
      simpa only [zero_div] using h.div_const (oziWeight i)
    refine squeeze_zero (fun X => (hf X i).1) ?_ hup
    intro X
    apply (le_div_iff₀ (ozi_weight_pos i)).mpr
    rw [mul_comm (f X i)]
    exact (ozi_weighted_summable (hf X)).le_tsum i
      (fun j _ => mul_nonneg (ozi_weight_pos j).le (hf X j).1)
  · intro h
    have ht (i : ℕ) : Tendsto (fun X => oziWeight i * f X i) atTop (𝓝 0) := by
      simpa only [mul_zero] using (h i).const_mul (oziWeight i)
    have hb : ∀ᶠ X in (atTop : Filter ℕ), ∀ i, ‖oziWeight i * f X i‖ ≤ oziWeight i := by
      refine Eventually.of_forall fun X i => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ozi_weight_pos i).le (hf X i).1)]
      exact mul_le_of_le_one_right (ozi_weight_pos i).le (hf X i).2
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (f := fun X i => oziWeight i * f X i)
        (g := fun _ : ℕ => (0 : ℝ)) ozi_weight_total.summable ht hb)

private theorem ozi_sq_mem (k X b : ℕ) : ‖oziMode k b X‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) (oziMode_le k b X)⟩

private theorem ozi_iff_sq_modes :
    OZI ↔ ∀ k b : ℕ, Tendsto (fun X => ‖oziMode k b X‖ ^ 2) atTop (𝓝 0) := by
  let row (X k : ℕ) := ∑' b : ℕ, oziWeight b * ‖oziMode k b X‖ ^ 2
  have hrow (X k : ℕ) : row X k ∈ Set.Icc (0 : ℝ) 1 :=
    ozi_weighted_mem (f := fun b => ‖oziMode k b X‖ ^ 2) (ozi_sq_mem k X)
  refine (ozi_weighted_zero_iff row hrow).trans ?_
  exact forall_congr' fun k =>
    ozi_weighted_zero_iff (fun X b => ‖oziMode k b X‖ ^ 2) (ozi_sq_mem k)

theorem ozi_of_modes (h : ∀ k b : ℕ, Tendsto (oziMode k b) atTop (𝓝 0)) : OZI := by
  apply ozi_iff_sq_modes.mpr
  intro k b
  simpa using (h k b).norm.pow 2

theorem ozi_mode_norm_sq_zero (h : OZI) (k b : ℕ) :
    Tendsto (fun X => ‖oziMode k b X‖ ^ 2) atTop (𝓝 0) :=
  ozi_iff_sq_modes.mp h k b

theorem ozi_mode_zero (h : OZI) (k b : ℕ) : Tendsto (oziMode k b) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (ozi_mode_norm_sq_zero h k b).sqrt

end BKQ
end
