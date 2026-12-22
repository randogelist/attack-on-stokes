import URHStage01.Spine.Arithmetic

/-! Rounding of the original biased word at a fixed node. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.ZetaWord
open Registry

/-- Finite sample before either rounding. -/
def ideal (x : Row) (m i : ℕ) : ℝ :=
  (x.bias : ℝ) * (harmonic (6 + i) : ℝ) +
    (x.pole : ℝ) / (5 + (i : ℝ)) -
    ∑ r ∈ Finset.Icc 2 m, x.coeff r / (r : ℝ)^(6 + i)

/-- The integer division in the code and the real floor on each digit
combine into a single floor. This includes negative digits. -/
theorem word_real (x : Row) (m i : ℕ) :
    word x.code m i =
      ⌊(m : ℝ)^4 * x.bias * (harmonic (6 + i) : ℝ)⌋ +
      ⌊(m : ℝ)^4 * x.pole / (5 + (i : ℝ))⌋ -
      ∑ r ∈ Finset.Icc 2 m,
        ⌊(m : ℝ)^4 * (x.coeff r / (r : ℝ)^(6 + i))⌋ := by
  simp only [word, Row.code]
  refine congrArg₂ (fun a b : ℤ => a - b) ?_ ?_
  · refine congrArg₂ (fun a b : ℤ => a + b) ?_ ?_
    · rw [← Rat.floor_cast (α := ℝ)]
      apply congrArg (fun z : ℝ => ⌊z⌋)
      push_cast <;> ring
    · rw [← Rat.floor_cast (α := ℝ)]
      apply congrArg (fun z : ℝ => ⌊z⌋)
      push_cast <;> ring
  · refine Finset.sum_congr rfl ?_
    intro r _
    rw [← Int.floor_div_cast_of_nonneg
      (n := (r : ℤ)^(6 + i)) (by positivity) ((m : ℝ)^4 * x.coeff r),
      Int.cast_pow, Int.cast_natCast, mul_div_assoc]

/-- The two positive summands lose at most two units. The subtracted
summands gain at most one unit per index. The costs have opposite signs. -/
private theorem signed_floor_loss (A B : ℝ) (f : ℕ → ℝ)
    (m : ℕ) (hm : 2 ≤ m) :
    |((⌊A⌋ + ⌊B⌋ - ∑ r ∈ Finset.Icc 2 m, ⌊f r⌋ : ℤ) : ℝ) -
      (A + B - ∑ r ∈ Finset.Icc 2 m, f r)| ≤ (m : ℝ) := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc : (Finset.Icc 2 m).card ≤ m := by
    rw [Nat.card_Icc]
    omega
  have hc' : ((Finset.Icc 2 m).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hc
  have lo : (∑ r ∈ Finset.Icc 2 m, (⌊f r⌋ : ℝ)) ≤
      ∑ r ∈ Finset.Icc 2 m, f r :=
    Finset.sum_le_sum (fun r _ => Int.floor_le (f r))
  have hi : (∑ r ∈ Finset.Icc 2 m, f r) ≤
      (∑ r ∈ Finset.Icc 2 m, (⌊f r⌋ : ℝ)) + (m : ℝ) := by
    calc
      _ ≤ ∑ r ∈ Finset.Icc 2 m, ((⌊f r⌋ : ℝ) + 1) :=
        Finset.sum_le_sum (fun r _ => (Int.lt_floor_add_one (f r)).le)
      _ = (∑ r ∈ Finset.Icc 2 m, (⌊f r⌋ : ℝ)) + ((Finset.Icc 2 m).card : ℝ) := by
        simp [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add le_rfl hc'
  simp only [Int.cast_sub, Int.cast_add, Int.cast_sum]
  apply abs_le.mpr
  constructor
  · linarith only [lo, hm', Int.lt_floor_add_one A, Int.lt_floor_add_one B]
  · linarith only [hi, Int.floor_le A, Int.floor_le B]

theorem sample_error_one (x : Row) (m i : ℕ) (hm : 2 ≤ m) :
    |(sample x.code m i : ℝ) - ideal x m i| ≤ 1 / (m : ℝ)^3 := by
  have hm0 : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hw : |(word x.code m i : ℝ) - (m : ℝ)^4 * ideal x m i| ≤ (m : ℝ) := by
    rw [word_real, ideal, mul_sub, mul_add, Finset.mul_sum,
      ← mul_assoc ((m : ℝ)^4) (x.bias : ℝ),
      ← mul_div_assoc ((m : ℝ)^4) (x.pole : ℝ)]
    exact signed_floor_loss _ _ (fun r => (m : ℝ)^4 *
      (x.coeff r / (r : ℝ)^(6 + i))) m hm
  have hs : (sample x.code m i : ℝ) =
      (word x.code m i : ℝ) / (m : ℝ)^4 := by
    unfold sample
    push_cast <;> rfl
  have he : (sample x.code m i : ℝ) - ideal x m i =
      ((word x.code m i : ℝ) - (m : ℝ)^4 * ideal x m i) / (m : ℝ)^4 := by
    rw [hs]
    field_simp <;> ring
  rw [he, abs_div, abs_of_pos (pow_pos hmR 4)]
  calc
    _ ≤ (m : ℝ) / (m : ℝ)^4 := div_le_div_of_nonneg_right hw (by positivity)
    _ = _ := by field_simp <;> ring

end URHConditional.ZetaWord
end
