import AlgebraicNormality.Spine.Core

namespace AlgebraicNormality.Analytic

noncomputable section

open Filter Finset Topology

/-- Shifting a prefix by `d` changes the sum by at most the two end pieces. -/
private theorem shift_bound {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (n d : ℕ) :
    |(∑ i ∈ range n, f i) - ∑ i ∈ range n, f (d + i)| ≤ 2 * (d : ℝ) := by
  have hend (t : ℕ) : |∑ i ∈ range d, f (t + i)| ≤ (d : ℝ) := by
    calc
      _ ≤ ∑ i ∈ range d, |f (t + i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hf (t + i)
      _ = _ := by simp
  have hleft : |∑ i ∈ range d, f i| ≤ (d : ℝ) := by simpa using hend 0
  have heq := Finset.sum_range_add f d n
  rw [Nat.add_comm d n, Finset.sum_range_add f n d] at heq
  obtain ⟨hl, hu⟩ := abs_le.mp hleft
  obtain ⟨hl', hu'⟩ := abs_le.mp (hend n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Average the shift estimate and extend the absolute block sums to any
larger horizon. -/
private theorem window_bound {r m n H : ℕ} {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1)
    (hm : 0 < m) (hn : n ≤ H) :
    |∑ i ∈ range n, f i| ≤
      (∑ i ∈ range H, |blockAvg r m f i|) + 2 * (r : ℝ) * (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have heq :
      (∑ i ∈ range n, f i) - (∑ i ∈ range n, blockAvg r m f i) =
        (∑ j ∈ range m, ((∑ i ∈ range n, f i) -
          ∑ i ∈ range n, f (i + r * j))) / (m : ℝ) := by
    unfold blockAvg mean
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    <;> ring
  have hdiff : |(∑ i ∈ range n, f i) - (∑ i ∈ range n, blockAvg r m f i)| ≤
      2 * (r : ℝ) * (m : ℝ) := by
    rw [heq, abs_div, abs_of_pos hm', div_le_iff₀ hm']
    calc
      _ ≤ ∑ j ∈ range m, |(∑ i ∈ range n, f i) - ∑ i ∈ range n, f (i + r * j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range m, 2 * (r : ℝ) * (m : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hj' : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
        calc
          _ ≤ 2 * (r : ℝ) * (j : ℝ) := by
            simpa only [Nat.add_comm (r * j), Nat.cast_mul, mul_assoc]
              using shift_bound hf n (r * j)
          _ ≤ _ := mul_le_mul_of_nonneg_left hj' (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (m : ℝ)]
  have hblock : |∑ i ∈ range n, blockAvg r m f i| ≤
      ∑ i ∈ range H, |blockAvg r m f i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun _ _ _ => abs_nonneg _)
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hdiff
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hblock
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The mean absolute sliding-block estimate on geometric horizons controls
all prefix means. The horizon just above `n` is at most `b ^ r` times `n`. -/
theorem transfer {b r : ℕ} (hb : 2 ≤ b) (hr : 0 < r) {f : ℕ → ℝ}
    (hf : ∀ i, |f i| ≤ 1)
    (h : Tendsto (fun m => mean (horizon b r m) (fun i => |blockAvg r m f i|))
      atTop (𝓝 0)) :
    Tendsto (fun n => mean n f) atTop (𝓝 0) := by
  let B := b ^ r
  have hB : 1 < B := by
    have hpow : b ^ 1 ≤ b ^ r := Nat.pow_le_pow_right (by omega) hr
    rw [pow_one] at hpow
    exact lt_of_lt_of_le (by omega : 1 < b) hpow
  have hB' : 1 < (B : ℝ) := by exact_mod_cast hB
  have herr : Tendsto (fun m : ℕ =>
      2 * (r : ℝ) * (m : ℝ) / (horizon b r m : ℝ)) atTop (𝓝 0) := by
    simpa only [B, horizon, Nat.cast_pow, pow_one, mul_zero, mul_div_assoc] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hB').const_mul (2 * (r : ℝ))
  have hlim := (h.add herr).const_mul (B : ℝ)
  simp only [zero_add, mul_zero] at hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (B ^ M), eventually_gt_atTop (0 : ℕ)] with n hn hn0
  let m := Nat.log B n + 1
  have hm : M ≤ m := (Nat.le_log_of_pow_le hB hn).trans (Nat.le_succ _)
  have hnH : n ≤ horizon b r m := (Nat.lt_pow_succ_log_self hB n).le
  have hHn : horizon b r m ≤ B * n := by
    change B ^ (Nat.log B n + 1) ≤ B * n
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self B hn0.ne')
  have hN : (0 : ℝ) < n := by exact_mod_cast hn0
  have hH : (0 : ℝ) < (horizon b r m : ℝ) := by exact_mod_cast hn0.trans_le hnH
  have hHn' : (horizon b r m : ℝ) ≤ (B : ℝ) * (n : ℝ) := by exact_mod_cast hHn
  have hs := window_bound (r := r) (m := m) hf (Nat.succ_pos _) hnH
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ?_ (hM m hm)
  unfold mean
  rw [abs_div, abs_of_pos hN, ← add_div, ← mul_div_assoc, div_le_div_iff₀ hN hH]
  calc
    _ ≤ |∑ i ∈ range n, f i| * ((B : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hHn' (abs_nonneg _)
    _ = (B : ℝ) * |∑ i ∈ range n, f i| * (n : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hN.le

end

end AlgebraicNormality.Analytic
