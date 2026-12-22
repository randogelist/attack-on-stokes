import URHPivot.Spine.PairSum
import URHConditional.Spine.Registry

/-! Uniform sample errors, including the signed divisions in word. -/
set_option autoImplicit false
namespace URHConditional.Pivot.PairError

-- The rounding calculation follows the project's S01Core.Stability proof.
private def digitQ (c : Code) (m r : ℕ) : ℚ := (c.digit m r : ℚ) / (m : ℚ)^4

private def partialQ (c : Code) (m i k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 2 k, digitQ c m r / (r : ℚ)^(6+i)

private def rawSample (c : Code) (m i : ℕ) : ℚ :=
  (c.bias : ℚ) * harmonic (6+i) + (c.pole : ℚ) / (5+(i : ℚ)) - partialQ c m i m

private theorem floor_gap (a b : ℤ) (hb : 0 < b) :
    0 ≤ (a : ℚ) / b - ((a / b : ℤ) : ℚ) ∧
    (a : ℚ) / b - ((a / b : ℤ) : ℚ) ≤ 1 := by
  have he : (↑(a % b) : ℚ) + (b : ℚ) * ↑(a / b) = (a : ℚ) := by
    exact_mod_cast Int.emod_add_mul_ediv a b
  have h0 : (0 : ℚ) ≤ ↑(a % b) := by exact_mod_cast Int.emod_nonneg a hb.ne'
  have h1 : (↑(a % b) : ℚ) < b := by exact_mod_cast Int.emod_lt_of_pos a hb
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · rw [sub_nonneg, le_div_iff₀ hb']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb']
    linarith

private theorem rounding (c : Code) (m i : ℕ) (hm : 2 ≤ m) :
    |sample c m i - rawSample c m i| ≤ 1 / (m : ℚ)^3 := by
  let A := (m : ℚ)^4 * c.bias * harmonic (6+i)
  let B := (m : ℚ)^4 * c.pole / (5+(i : ℚ))
  let t (r : ℕ) := (c.digit m r : ℚ) / (r : ℚ)^(6+i)
  let u (r : ℕ) := c.digit m r / (r : ℤ)^(6+i)
  let J := Finset.Icc 2 m
  have hq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have mp : (0 : ℚ) < m := by linarith
  have ht (r : ℕ) (hr : r ∈ J) : 0 ≤ t r - (u r : ℚ) ∧ t r - (u r : ℚ) ≤ 1 := by
    have hrp : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hr).1
    have h := floor_gap (c.digit m r) ((r : ℤ)^(6+i)) (by positivity)
    push_cast at h
    exact h
  have htl : 0 ≤ ∑ r ∈ J, (t r - (u r : ℚ)) :=
    Finset.sum_nonneg fun r hr => (ht r hr).1
  have htu : (∑ r ∈ J, (t r - (u r : ℚ))) ≤ (m : ℚ) := by
    have hcard : J.card ≤ m := by
      dsimp [J]
      rw [Nat.card_Icc]
      omega
    calc
      _ ≤ ∑ _r ∈ J, (1 : ℚ) := Finset.sum_le_sum fun r hr => (ht r hr).2
      _ = (J.card : ℚ) := by simp
      _ ≤ (m : ℚ) := by exact_mod_cast hcard
  have e : sample c m i - rawSample c m i =
      ((⌊A⌋ : ℚ) - A + ((⌊B⌋ : ℚ) - B) +
        ∑ r ∈ J, (t r - (u r : ℚ))) / (m : ℚ)^4 := by
    have hpart : partialQ c m i m = (∑ r ∈ J, t r) / (m : ℚ)^4 := by
      unfold partialQ
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [digitQ, t]
      ring
    rw [Finset.sum_sub_distrib]
    unfold sample word rawSample
    rw [hpart]
    push_cast
    simp only [J, u, A, B]
    field_simp
    <;> ring
  rw [e, abs_div, abs_of_pos (pow_pos mp 4)]
  have hh : 1 / (m : ℚ)^3 = (m : ℚ) / (m : ℚ)^4 := by field_simp
  rw [hh]
  apply div_le_div_of_nonneg_right _ (pow_pos mp 4).le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le A, Int.lt_floor_add_one A, Int.floor_le B,
    Int.lt_floor_add_one B]


theorem weighted_sample (c : Code) (m i : ℕ) (hm : 2 ≤ m) (hi : i < m)
    (pole : c.pole ≤ 1) (size : ∀ r : ℕ, 2 ≤ r → r ≤ m →
      |c.digit m r| ≤ 2 * (m:ℤ)^4 * (r:ℤ)) :
    (11 + 2*(i:ℚ)) * |sample c m i - (c.bias:ℚ) * URHConditional.harmonic (6+i)| ≤ 32 := by
  let d : ℚ := 11 + 2*(i:ℚ)
  have md : 0 < d := by unfold d; positivity
  have hq : (2:ℚ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℚ) < m := by linarith
  have h₁ : d ≤ 8*(m:ℚ) := by
    dsimp only [d]
    linarith [show (i:ℚ) ≤ m by exact_mod_cast hi.le]
  have h₂ : (4:ℚ) ≤ (m:ℚ)^2 := by nlinarith
  have hpos := mul_le_mul_of_nonneg_left h₂ mp.le
  have hR : d * |sample c m i - rawSample c m i| ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (rounding c m i hm) md.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos mp 3)]
    linarith only [h₁, hpos]
  have hB : d * |(c.pole:ℚ) / (5+(i:ℚ))| ≤ 3 := by
    have hp : (c.pole:ℚ) ≤ 1 := by exact_mod_cast pole
    rw [abs_of_nonneg (by positivity : 0 ≤ (c.pole:ℚ) / (5+(i:ℚ))),
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine (mul_le_of_le_one_right md.le hp).trans ?_
    dsimp only [d]
    linarith [show (0:ℚ) ≤ i by positivity]
  have hT : d * |partialQ c m i m| ≤ 22 := by
    have he : partialQ c m i m =
        (∑ r ∈ Finset.Icc 2 m, (c.digit m r:ℚ)/(r:ℚ)^(6+i)) / (m:ℚ)^4 := by
      unfold partialQ
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold digitQ
      ring
    rw [he, abs_div, abs_of_pos (pow_pos mp 4), ← mul_div_assoc, div_le_iff₀ (pow_pos mp 4)]
    exact pair_sum c m i hm size
  change d * _ ≤ _
  rw [show sample c m i - (c.bias:ℚ) * URHConditional.harmonic (6+i) =
    ((sample c m i - rawSample c m i) + (c.pole:ℚ) / (5+(i:ℚ))) + (-partialQ c m i m)
    by unfold rawSample; ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) md.le).trans ?_
  rw [abs_neg, mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) md.le) hT).trans ?_
  rw [mul_add]
  linarith only [hR, hB]

theorem digit_bound_one (x : Registry.Row) (m : ℕ) (hm : 2 ≤ m)
    (h : ∀ r : ℕ, 2 ≤ r → |x.coeff r| ≤ (r : ℝ))
    (r : ℕ) (hr : 2 ≤ r) (_ : r ≤ m) :
    |x.code.digit m r| ≤ 2 * (m:ℤ)^4 * (r:ℤ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hp4 : (1:ℝ) ≤ (m:ℝ)^4 := one_le_pow₀ hm'
  have hmr : (1:ℝ) ≤ (m:ℝ)^4 * (r:ℝ) := by nlinarith only [hp4, hr']
  have hc : |(m:ℝ)^4 * x.coeff r| ≤ (m:ℝ)^4 * (r:ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^4)]
    exact mul_le_mul_of_nonneg_left (h r hr) (by positivity)
  have hz : |(⌊(m:ℝ)^4 * x.coeff r⌋ : ℝ)| ≤ 2 * (m:ℝ)^4 * (r:ℝ) := by
    have hh := abs_le.mp hc
    rw [abs_le]
    constructor <;> linarith only [hh.1, hh.2, hmr, Int.floor_le ((m:ℝ)^4 * x.coeff r),
      Int.lt_floor_add_one ((m:ℝ)^4 * x.coeff r)]
  change |⌊(m:ℝ)^4 * x.coeff r⌋| ≤ _
  exact_mod_cast hz

end URHConditional.Pivot.PairError

#print axioms URHConditional.Pivot.PairError.weighted_sample
