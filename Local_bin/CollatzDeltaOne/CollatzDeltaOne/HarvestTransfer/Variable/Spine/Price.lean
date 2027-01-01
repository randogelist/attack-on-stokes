import CollatzDeltaOne.PrimeTransfer.Prices.RefinedDensity

/-!
Use the actual strict upper bound on the number of steps.  The lower
estimate adapts ShortPaths.lower_from in PrimeTransfer/Prices/Unconditional
at project revision 8945968f0fb44cca106c34057b3fb99fdb9075fa.
-/
namespace CollatzDeltaOne.HarvestTransfer.Variable
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Windows
open CollatzDeltaOne.Positive.Effective
open Filter Topology CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

noncomputable def price (p : ℕ) : ℝ :=
  2544000 / 1000000 * (1 / (16 * (2:ℝ)^p) / CollatzDeltaOne.drift)

theorem lower_from (e : Weighted.Estimate) (p : ℕ)
    (reach : ∀ y : ℕ, y % 3 ≠ 0 → ∃ z, z ≡ y [MOD 3^e.rank] ∧
      ∃ k : ℕ, k < p ∧ orbit k z = 4)
    {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    price p ≤ δ := by
  obtain ⟨A, ha, _, _, hl⟩ := CollatzDeltaOne.density_limit
  rw [tendsto_nhds_unique hd hl, price, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ drift_pos.le
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 4)
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  let t := e.start + N
  obtain ⟨z, ⟨k, hk, ho⟩, hv⟩ :=
    e.high_on (P := fun z => ∃ k : ℕ, k < p ∧ orbit k z = 4) reach
      (show e.start ≤ t from Nat.le_add_right _ _)
  refine ⟨k+t, (Nat.le_add_left N e.start).trans (Nat.le_add_left t k), ?_⟩
  refine (sub_le_self _ he.le).trans ((Weighted.period_gain hk).trans ?_)
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm (Inverse.weight _)]
  exact hv.trans ((Weighted.sample_upper e.stride _ _).trans (mass_le_orbit _ ho))

theorem price_anti {p q : ℕ} (h : p < q) : price q < price p := by
  have hp : (0 : ℝ) < 16 * (2 : ℝ)^p := by positivity
  have hpow : 16 * (2 : ℝ)^p < 16 * (2 : ℝ)^q :=
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) h) (by norm_num)
  unfold price
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (one_div_lt_one_div_of_lt hp hpow) drift_pos)
    (by norm_num : (0:ℝ) < 2544000 / 1000000)

private theorem drift_price :
    16 * CollatzDeltaOne.drift < (2544000 : ℝ) / 1000000 := by
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  unfold CollatzDeltaOne.drift
  rw [show (4 : ℝ) / 3 = (6 / 5) * (10 / 9) by norm_num,
    Real.log_mul (by norm_num : (6 : ℝ) / 5 ≠ 0) (by norm_num : (10 : ℝ) / 9 ≠ 0)]
  linarith only [h₁, h₂]

theorem binary (p : ℕ) : 1 / (2:ℝ)^p < price p := by
  rw [price, div_div, ← mul_div_assoc, mul_one]
  have ht : (0:ℝ) < (2:ℝ)^p := by positivity
  have hd := mul_pos (by positivity : (0:ℝ) < 16 * (2:ℝ)^p) drift_pos
  apply (div_lt_div_iff₀ ht hd).mpr
  rw [one_mul, mul_comm 16 ((2:ℝ)^p), mul_assoc ((2:ℝ)^p) 16,
    mul_comm ((2:ℝ)^p) (16 * CollatzDeltaOne.drift)]
  exact mul_lt_mul_of_pos_right drift_price ht

end CollatzDeltaOne.HarvestTransfer.Variable
