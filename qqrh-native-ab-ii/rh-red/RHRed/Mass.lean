import RHRed.Box

/-! Uniform mass of the integrated zero sum at conductor one.
At height H the extra denominator saves a factor H. Increasing H by
eight at most quadruples the squared logarithm in the reciprocal bound.
The resulting geometric estimate only needs finite sums. -/

noncomputable section
namespace RHRed.Box

/-- The total weight of the zeros below any truncation height is bounded
independently of that height, with their analytic multiplicities included. -/
theorem bounded_mass :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (T : ℝ) (hT : 2 ≤ T),
      (∑ z ∈ (zeros_finite hT).toFinset, weight z) ≤ M := by
  classical
  obtain ⟨B, K, hB, hK, hrec⟩ := NativeDonor.reciprocal principal primitive_one
  let R (H : ℝ) := B * (K + Real.log (8 * H)) ^ 2 / H
  have hR (H : ℝ) (hH : 1 ≤ H) : 0 ≤ R H :=
    div_nonneg (mul_nonneg hB (sq_nonneg _)) (zero_le_one.trans hH)
  have halve (H : ℝ) (hH : 1 ≤ H) : 2 * R (8 * H) ≤ R H := by
    have hpos : 0 < H := zero_lt_one.trans_le hH
    have h8 : 8 ≤ 8 * H := by linarith
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h8
    have hleft : 0 ≤ K + Real.log (8 * (8 * H)) := by
      exact add_nonneg (by linarith) (Real.log_nonneg (by linarith))
    have hright : K + Real.log (8 * (8 * H)) ≤ 2 * (K + Real.log (8 * H)) := by
      rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by positivity : 8 * H ≠ 0)]
      linarith only [hK, hlog]
    calc
      _ ≤ 2 * (B * (2 * (K + Real.log (8 * H))) ^ 2 / (8 * H)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hleft hright 2) hB)
          (by positivity)) (by norm_num)
      _ = R H := by
        dsimp [R]
        field_simp
        ring
  -- This estimate also handles the initial box, since Re(z + 1) ≥ 1.
  have shell (H : ℝ) (hH : 1 ≤ H) (s : Finset ℂ)
      (hs : ∀ z ∈ s, z ∈ zeros (8 * H)) (hd : ∀ z ∈ s, H ≤ ‖z + 1‖) :
      (∑ z ∈ s, weight z) ≤ R H := by
    have hpos : 0 < H := zero_lt_one.trans_le hH
    have hT : 2 ≤ 8 * H := by linarith
    have hsum : (∑ᶠ z ∈ zeros (8 * H), mult z / ‖z‖) ≤
        B * (K + Real.log (8 * H)) ^ 2 := hrec _ hT
    rw [finsum_mem_eq_finite_toFinset_sum _ (zeros_finite hT)] at hsum
    calc
      _ ≤ ∑ z ∈ s, mult z / ‖z‖ / H := Finset.sum_le_sum fun z hz =>
        div_le_div_of_nonneg_left (div_nonneg (mult_nonneg z) (norm_nonneg z)) hpos (hd z hz)
      _ = (∑ z ∈ s, mult z / ‖z‖) / H :=
        (Finset.sum_div s (fun z => mult z / ‖z‖) H).symm
      _ ≤ R H := by
        apply div_le_div_of_nonneg_right _ hpos.le
        refine le_trans ?_ hsum
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro z hz
          exact (zeros_finite hT).mem_toFinset.mpr (hs z hz)
        · intro z _ _
          exact div_nonneg (mult_nonneg z) (norm_nonneg z)
  -- Reserve R(8^n) for all subsequent shells.
  have boxes : ∀ (n : ℕ) (s : Finset ℂ), (∀ z ∈ s, z ∈ zeros (8 * 8 ^ n)) →
      (∑ z ∈ s, weight z) + R (8 ^ n) ≤ 2 * R 1 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [pow_zero] at hs ⊢
      have hd (z : ℂ) (hz : z ∈ s) : 1 ≤ ‖z + 1‖ := by
        refine le_trans ?_ (Complex.re_le_norm (z + 1))
        rw [Complex.add_re, Complex.one_re]
        exact le_add_of_nonneg_left (hs z hz).1.le
      rw [two_mul]
      exact add_le_add (shell 1 le_rfl s hs hd) le_rfl
    | succ n ih =>
      intro s hs
      rw [pow_succ'] at hs ⊢
      let p (z : ℂ) := |z.im| < 8 * (8 : ℝ) ^ n
      have hlow := ih (s.filter p) (by
        intro z hz
        obtain ⟨hzs, hp⟩ := Finset.mem_filter.mp hz
        obtain ⟨a, b, _, c⟩ := hs z hzs
        exact ⟨a, b, hp, c⟩)
      have hn : (1 : ℝ) ≤ 8 ^ n := one_le_pow₀ (by norm_num)
      have hhigh := shell (8 * 8 ^ n) (by linarith) (s.filter (fun z => ¬ p z))
        (fun z hz => hs z (Finset.mem_filter.mp hz).1) (by
          intro z hz
          have him : 8 * (8 : ℝ) ^ n ≤ |z.im| :=
            le_of_not_gt (Finset.mem_filter.mp hz).2
          exact him.trans (by simpa only [Complex.add_im, Complex.one_im, add_zero] using
            Complex.abs_im_le_norm (z + 1)))
      rw [← Finset.sum_filter_add_sum_filter_not s p weight]
      linarith only [hlow, hhigh, halve _ hn]
  refine ⟨2 * R 1, mul_nonneg (by norm_num) (hR 1 le_rfl), ?_⟩
  intro T hT
  obtain ⟨n, _, htop⟩ := exists_nat_pow_near (by linarith : 1 ≤ T) (by norm_num : (1 : ℝ) < 8)
  rw [pow_succ'] at htop
  have hb := boxes n (zeros_finite hT).toFinset (by
    intro z hz
    obtain ⟨a, b, hi, c⟩ := (zeros_finite hT).mem_toFinset.mp hz
    exact ⟨a, b, hi.trans htop, c⟩)
  exact (le_add_of_nonneg_right (hR (8 ^ n) (one_le_pow₀ (by norm_num)))).trans hb

end RHRed.Box
end
