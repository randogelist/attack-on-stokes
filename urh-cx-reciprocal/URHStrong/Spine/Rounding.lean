import URHStrong.Spine.Moments

/-! Signed rounding for the very same natural and integer denominators as word. -/
set_option autoImplicit false
noncomputable section
namespace URHStrong.Moments
open Finset
open URHConditional (Code word sample)

def scaled (c : Code) (m r : ℕ) : ℝ := (c.digit m r : ℝ)/(m : ℝ)^4

def raw (c : Code) (m i : ℕ) : ℝ :=
  (c.bias : ℝ) * (URHConditional.harmonic (6+i) : ℝ) + (c.pole : ℝ) / (5+(i : ℝ)) -
    ∑ r ∈ Icc 2 m, scaled c m r / (r : ℝ)^(6+i)

theorem scaled_abs (c : Code) (m r : ℕ) : |scaled c m r| = (digitSize c m r : ℝ) := by
  unfold scaled digitSize
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)^4)]
  simp

private theorem floor_pair (q : ℚ) :
    (⌊q⌋ : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (⌊q⌋ : ℝ) + 1 := by
  constructor
  · exact_mod_cast Int.floor_le q
  · exact_mod_cast (Int.lt_floor_add_one q).le

private theorem div_pair (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℤ) : ℝ) + 1 := by
  have hh : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have lo : a / b * b ≤ a := by
    linarith only [Int.emod_add_mul_ediv a b, Int.emod_nonneg a hb.ne']
  have hi : a ≤ (a / b + 1) * b := by
    linarith only [Int.emod_add_mul_ediv a b, Int.emod_lt_of_pos a hb]
  constructor
  · apply (le_div_iff₀ hh).mpr
    exact_mod_cast lo
  · apply (div_le_iff₀ hh).mpr
    exact_mod_cast hi

private theorem word_error (c : Code) (m i : ℕ) (hm : 2 ≤ m) :
    |(word c m i : ℝ) - (m : ℝ)^4 * raw c m i| ≤ (m : ℝ) := by
  let a : ℚ := (m : ℚ)^4 * (c.bias : ℚ) * URHConditional.harmonic (6+i)
  let b : ℚ := (m : ℚ)^4 * (c.pole : ℚ) / (5+(i : ℚ))
  let t (r : ℕ) : ℝ := (c.digit m r : ℝ) / (r : ℝ)^(6+i)
  let q (r : ℕ) : ℤ := c.digit m r / (r : ℤ)^(6+i)
  have he : (m : ℝ)^4 * raw c m i = (a : ℝ) + (b : ℝ) - ∑ r ∈ Icc 2 m, t r := by
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    unfold raw
    dsimp only [a, b, t, scaled]
    push_cast
    rw [mul_sub, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro r hr
      have hh : (0:ℝ) < r := by
        exact_mod_cast (show 0 < r by have := (mem_Icc.mp hr).1; omega)
      field_simp <;> ring
  have hd (r : ℕ) (hr : r ∈ Icc 2 m) :
      (q r : ℝ) ≤ t r ∧ t r ≤ (q r : ℝ) + 1 := by
    have hr' : (0 : ℤ) < r := by
      exact_mod_cast (show 0 < r by have := (mem_Icc.mp hr).1; omega)
    simpa only [q, t, Int.cast_pow, Int.cast_natCast] using
      div_pair (c.digit m r) ((r : ℤ)^(6+i)) (by positivity)
  have h₁ := Finset.sum_le_sum (s := Icc 2 m) (fun r hr => (hd r hr).1)
  have h₂ := Finset.sum_le_sum (s := Icc 2 m) (fun r hr => (hd r hr).2)
  have hc : ((Icc 2 m).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show (Icc 2 m).card ≤ m by rw [Nat.card_Icc]; omega)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h₂
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨ha, ha'⟩ := floor_pair a
  obtain ⟨hb, hb'⟩ := floor_pair b
  rw [he]
  change |((⌊a⌋ + ⌊b⌋ - ∑ r ∈ Icc 2 m, q r : ℤ) : ℝ) - _| ≤ _
  rw [Int.cast_sub, Int.cast_add, Int.cast_sum]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sample_error (c : Code) (m i : ℕ) (hm : 2 ≤ m) :
    |(sample c m i : ℝ) - raw c m i| ≤ 1/(m : ℝ)^3 := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have eq : (sample c m i : ℝ) - raw c m i =
      ((word c m i : ℝ) - (m:ℝ)^4 * raw c m i)/(m:ℝ)^4 := by
    unfold sample
    push_cast
    field_simp
    <;> ring
  rw [eq, abs_div, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^4)]
  calc
    _ ≤ (m:ℝ)/(m:ℝ)^4 :=
      div_le_div_of_nonneg_right (word_error c m i hm) (by positivity)
    _ = _ := by field_simp <;> ring

end URHStrong.Moments
end
