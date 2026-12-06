import Intermediate.Bridge11
import Intermediate.Bridge12

/-! B13 joins uniform integer witnesses with an infinite strictly decreasing
family of irrational values. Both prerequisite bridge sources exist before
this assembly. Native build evidence is separate from this source. -/
namespace IrrationalityOperator.Intermediate

/-- The first indexed member is exactly the previously proved concrete value. -/
theorem B13_original_member : cubicFamilyItem 0 = ternaryValue := by
  rfl

/-- Every indexed item is irrational and has the explicit integer witness family. -/
theorem B13_every_member_witness (k : ℕ) :
    Irrational (cubicFamilyItem k) ∧
      ∀ n : ℕ,
        0 < (cubicDenominator (k + 2) n : ℝ) * cubicFamilyItem k -
          (cubicNumerator (k + 2) n : ℝ) ∧
        (cubicDenominator (k + 2) n : ℝ) * cubicFamilyItem k -
          (cubicNumerator (k + 2) n : ℝ) ≤
            3 / (((k + 2 : ℕ) : ℝ)^(3^n))^2 := by
  simpa only [cubicFamilyItem] using
    B11_cubic_irrational_witness (k + 2) (Nat.le_add_left 2 k)

/-- An infinite family of distinct irrational values, each with explicit
positive integer-coefficient residuals at every precision index. -/
theorem B13_infinite_witnessed_irrational_family :
    StrictAnti cubicFamilyItem ∧
      Set.Infinite (Set.range cubicFamilyItem) ∧
      ∀ k : ℕ,
        Irrational (cubicFamilyItem k) ∧
          ∀ n : ℕ,
            0 < (cubicDenominator (k + 2) n : ℝ) * cubicFamilyItem k -
              (cubicNumerator (k + 2) n : ℝ) ∧
            (cubicDenominator (k + 2) n : ℝ) * cubicFamilyItem k -
              (cubicNumerator (k + 2) n : ℝ) ≤
                3 / (((k + 2 : ℕ) : ℝ)^(3^n))^2 := by
  exact ⟨B12_cubic_family_strictAnti, B12_cubic_family_infinite,
    B13_every_member_witness⟩

end IrrationalityOperator.Intermediate
