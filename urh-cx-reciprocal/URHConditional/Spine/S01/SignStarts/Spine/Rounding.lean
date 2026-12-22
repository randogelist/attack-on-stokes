import URHConditional.Spine.S01.SignStarts.Spine.Core

/-!
The signed digit floor and the Euclidean quotient together lose less
than one unit, including at negative coefficients.  The two positive
floors and the subtracted terms contribute in opposite directions.
-/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.SignStarts

private theorem quotient_gap (x : ℝ) (b : ℤ) (hb : 0 < b) :
    0 ≤ x / (b : ℝ) - ((⌊x⌋ / b : ℤ) : ℝ) ∧
    x / (b : ℝ) - ((⌊x⌋ / b : ℤ) : ℝ) ≤ 1 := by
  have he : (↑(⌊x⌋ % b) : ℝ) + (b : ℝ) * ↑(⌊x⌋ / b) = (⌊x⌋ : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv ⌊x⌋ b
  have h0 : (0 : ℝ) ≤ ↑(⌊x⌋ % b) := by
    exact_mod_cast Int.emod_nonneg ⌊x⌋ hb.ne'
  have hu : ⌊x⌋ % b + 1 ≤ b := by
    have := Int.emod_lt_of_pos ⌊x⌋ hb
    omega
  have h1 : (↑(⌊x⌋ % b) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hu
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [sub_nonneg, le_div_iff₀ hb']
    linarith only [he, h0, Int.floor_le x]
  · rw [sub_le_iff_le_add, div_le_iff₀ hb']
    linarith only [he, h1, Int.lt_floor_add_one x]

private theorem cast_gap (x : ℚ) :
    (⌊x⌋ : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (⌊x⌋ : ℝ) + 1 := by
  have hlo : (((⌊x⌋ : ℤ) : ℚ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast Int.floor_le x
  have hhi : (x : ℝ) ≤ (((⌊x⌋ : ℤ) : ℚ) : ℝ) + 1 := by
    exact_mod_cast (Int.lt_floor_add_one x).le
  push_cast at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Finite sample error for the original signed arithmetic encoding.
The right hand side is independent of degree, bias and pole. -/
theorem sample_error_sharp (e : EulerData) (N i : ℕ) (hN : 2 ≤ N) :
    |(sample e.toCode N i : ℝ) - ideal e N i| ≤ 1 / (N : ℝ)^3 := by
  let A : ℚ := (N : ℚ)^4 * e.bias * harmonic (6+i)
  let B : ℚ := (N : ℚ)^4 * e.pole / (5+(i : ℚ))
  let t (r : ℕ) := (N : ℝ)^4 * e.coeff r / (r : ℝ)^(6+i)
  let u (r : ℕ) := ⌊(N : ℝ)^4 * e.coeff r⌋ / (r : ℤ)^(6+i)
  let J := Finset.Icc 2 N
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have ht (r : ℕ) (hr : r ∈ J) : 0 ≤ t r - (u r : ℝ) ∧ t r - (u r : ℝ) ≤ 1 := by
    have hrp : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hr).1
    have h := quotient_gap ((N : ℝ)^4 * e.coeff r) ((r : ℤ)^(6+i)) (by positivity)
    push_cast at h
    exact h
  have hlo : 0 ≤ ∑ r ∈ J, (t r - (u r : ℝ)) :=
    Finset.sum_nonneg fun r hr => (ht r hr).1
  have hhi : (∑ r ∈ J, (t r - (u r : ℝ))) ≤ (N : ℝ) := by
    have hcard : J.card ≤ N := by
      dsimp [J]
      rw [Nat.card_Icc]
      omega
    calc
      _ ≤ ∑ _r ∈ J, (1 : ℝ) := Finset.sum_le_sum fun r hr => (ht r hr).2
      _ = (J.card : ℝ) := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast hcard
  have ha := cast_gap A
  have hb := cast_gap B
  have hg : |(⌊A⌋ : ℝ) + (⌊B⌋ : ℝ) - (∑ r ∈ J, (u r : ℝ)) -
      ((A : ℝ) + (B : ℝ) - ∑ r ∈ J, t r)| ≤ (N : ℝ) := by
    rw [Finset.sum_sub_distrib] at hlo hhi
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi, ha.1, ha.2, hb.1, hb.2, hn]
  have hs : (sample e.toCode N i : ℝ) =
      ((⌊A⌋ : ℝ) + (⌊B⌋ : ℝ) - (∑ r ∈ J, (u r : ℝ))) / (N : ℝ)^4 := by
    change (((((⌊A⌋ + ⌊B⌋ - ∑ r ∈ J, u r : ℤ) : ℚ) / (N : ℚ)^4) : ℚ) : ℝ) = _
    push_cast
    <;> rfl
  have hi : ideal e N i =
      ((A : ℝ) + (B : ℝ) - ∑ r ∈ J, t r) / (N : ℝ)^4 := by
    have he : (∑ r ∈ J, t r) =
        (N : ℝ)^4 * ∑ r ∈ J, e.coeff r / (r : ℝ)^(6+i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [t]
      ring
    rw [he]
    unfold ideal
    dsimp only [A, B, J]
    push_cast
    field_simp
    <;> ring
  rw [hs, hi, ← sub_div, abs_div, abs_of_pos (pow_pos hn0 4)]
  calc
    _ ≤ (N : ℝ) / (N : ℝ)^4 := div_le_div_of_nonneg_right hg (pow_pos hn0 4).le
    _ = _ := by field_simp

theorem sample_error (e : EulerData) (N i : ℕ) (hN : 2 ≤ N) :
    |(sample e.toCode N i : ℝ) - ideal e N i| ≤ 2 / (N : ℝ)^3 :=
  (sample_error_sharp e N i hN).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.sample_error
