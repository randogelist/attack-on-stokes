import QQRH_PartB.Spine.Rounding

namespace QQRHPrimeRootArithmetic.PartB

private theorem discrete_bernoulli (k n : ℕ) :
    (k + n) * k ^ n ≤ k * (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      _ = ((k + n + 1) * k) * k ^ n := by ring
      _ ≤ ((k + n) * (k + 1)) * k ^ n := by
        exact Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((k + n) * k ^ n) * (k + 1) := by ring
      _ ≤ (k * (k + 1) ^ n) * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem firstThreshold {k : ℕ} (hk : 0 < k) :
    4 * k ^ (k * (k + 1)) ≤ (k + 1) ^ (k * (k + 1)) := by
  have hb : 2 * k ^ k ≤ (k + 1) ^ k := by
    apply le_of_mul_le_mul_left _ hk
    simpa only [← mul_assoc, mul_two] using (discrete_bernoulli k k)
  have he : 4 ≤ 2 ^ (k + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k + 1)
  have h := Nat.pow_le_pow_left hb (k + 1)
  rw [mul_pow] at h
  rw [pow_mul, pow_mul]
  exact (Nat.mul_le_mul_right _ he).trans h

theorem thresholdIndex_lt_four {s u : ℕ} (hu : u < 4 * s) :
    thresholdIndex s u = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold thresholdIndex
  apply Finset.sup_le
  intro k hk
  obtain ⟨_, hkpos, hbad⟩ := Finset.mem_filter.mp hk
  have hlt : u * k ^ (k * (k + 1)) < s * (k + 1) ^ (k * (k + 1)) := by
    calc
      _ < (4 * s) * k ^ (k * (k + 1)) := Nat.mul_lt_mul_of_pos_right hu (by positivity)
      _ = s * (4 * k ^ (k * (k + 1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (firstThreshold hkpos)
  exact (not_lt_of_ge hbad hlt).elim

theorem score_eq_zero_of_lt_four (m : ℕ)
    (hs : ∀ h ∈ widths m, ∀ b : Bool, (sample m h b).natAbs < 4 * scale m) :
    score m = 0 := by
  unfold score
  split
  · rfl
  · apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro h hh
    have hu : amplitude m h < 4 * scale m :=
      max_lt (by have := scale_pos m; omega) (max_lt (hs h hh false) (hs h hh true))
    apply le_of_eq
    rw [thresholdIndex_lt_four hu, Nat.mul_zero]

/-- Only indices above a fixed bound are needed. -/
def EventualRaw : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ h ∈ widths m, ∀ b : Bool, |raw m h b| ≤ 15 / 4

theorem score_eventually_zero (R : TermRounding) (G : EventualRaw) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, score m = 0 := by
  obtain ⟨m₀, hG⟩ := G
  refine ⟨max m₀ 1024, fun m hm => ?_⟩
  apply score_eq_zero_of_lt_four
  intro h hh b
  have hs : (0 : ℝ) < scale m := by exact_mod_cast scale_pos m
  have hd := rounding_le R ((le_max_right _ _).trans hm) hh b
  have he := mul_le_mul_of_nonneg_left (hG m ((le_max_left _ _).trans hm) h hh b) hs.le
  have ha := abs_add_le ((sample m h b : ℝ) - (scale m : ℝ) * raw m h b)
    ((scale m : ℝ) * raw m h b)
  rw [sub_add_cancel, abs_mul (scale m : ℝ), abs_of_nonneg hs.le] at ha
  have hf : |(sample m h b : ℝ)| < 4 * (scale m : ℝ) := by linarith only [hs, ha, hd, he]
  have hi : |sample m h b| < 4 * (scale m : ℤ) := by exact_mod_cast hf
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

end QQRHPrimeRootArithmetic.PartB
