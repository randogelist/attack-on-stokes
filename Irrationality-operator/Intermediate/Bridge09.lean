import Intermediate.Edge10
import Intermediate.Bridge08
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith

/-! B09 joins the exact integer prefix from E10 to the convergent,
irrational concrete series from B08. It supplies explicit positive
residuals of integer linear forms with an all-index upper bound. Native build evidence
is separate from this source. -/

namespace IrrationalityOperator.Intermediate

open BigOperators

private theorem b09_ternary_cube (j : ℕ) :
    (2 : ℝ)^(3^(j + 1)) = ((2 : ℝ)^(3^j))^3 := by
  rw [pow_succ (3 : ℕ) j, pow_mul]

private theorem b09_ternary_term_ratio (j : ℕ) :
    seriesTerm (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) (j + 1) ≤
      (1/2 : ℝ) * seriesTerm (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) j := by
  let a : ℝ := (2 : ℝ)^(3^j)
  have ha2 : (2 : ℝ) ≤ a := E10_ternary_base_ge_two j
  have ha : 0 < a := by linarith
  have hsquare : (4 : ℝ) ≤ a^2 := by nlinarith [sq_nonneg (a - 2)]
  have hscaled := mul_le_mul_of_nonneg_right hsquare ha.le
  have hden : 2 * (a + 1) ≤ a^3 + 1 := by
    nlinarith only [hscaled, ha2]
  rw [B08_ternary_term_eq (j + 1), B08_ternary_term_eq j, b09_ternary_cube]
  change (1 : ℝ) / (a^3 + 1) ≤ (1/2 : ℝ) * (1 / (a + 1))
  calc
    (1 : ℝ) / (a^3 + 1) ≤ 1 / (2 * (a + 1)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < a^3 + 1)
        (by positivity : 0 < 2 * (a + 1))).2
      simpa only [one_mul] using hden
    _ = (1/2 : ℝ) * (1 / (a + 1)) := by
      field_simp [show a + 1 ≠ 0 by linarith]
      <;> ring

private theorem b09_partialSum_eq_sum (A B : ℕ → ℕ) (n : ℕ) :
    partialSum A B n = ∑ j ∈ Finset.range n, seriesTerm A B j := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp only [partialSum, Finset.sum_range_succ, ih]

/-- Every concrete tail is bounded explicitly; no eventual cutoff is needed. -/
theorem B09_ternary_tail_bound (m : ℕ) :
    ternaryValue - partialSum (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) m ≤
      2 / (2 : ℝ)^(3^m) := by
  let f : ℕ → ℝ := seriesTerm (fun _ : ℕ => 1) (lacunaryB 2 3 1 1)
  have hgeom (k : ℕ) : f (k + m) ≤ (1/2 : ℝ)^k * f m := by
    have hk := le_geom (u := fun i : ℕ => f (i + m))
      (c := (1/2 : ℝ)) (by norm_num) k (by
        intro i hi
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using b09_ternary_term_ratio (i + m))
    simpa only [Nat.zero_add] using hk
  have ht : Summable (fun k : ℕ => f (k + m)) :=
    (summable_nat_add_iff m).2 B08_ternary_summable
  have hsum : (∑' k : ℕ, f (k + m)) ≤ 2 * f m := by
    exact hasSum_le hgeom ht.hasSum (hasSum_geometric_two.mul_right (f m))
  have hsplit :
      partialSum (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) m +
          (∑' k : ℕ, f (k + m)) = ternaryValue := by
    simpa only [b09_partialSum_eq_sum, ternaryValue, seriesValue] using
      B08_ternary_summable.sum_add_tsum_nat_add m
  have hmono : (1 : ℝ) / ((2 : ℝ)^(3^m) + 1) ≤
      1 / (2 : ℝ)^(3^m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith
  calc
    ternaryValue - partialSum (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) m =
        ∑' k : ℕ, f (k + m) := by linarith only [hsplit]
    _ ≤ 2 * f m := hsum
    _ = 2 * ((1 : ℝ) / ((2 : ℝ)^(3^m) + 1)) := by
      rw [show f m = (1 : ℝ) / ((2 : ℝ)^(3^m) + 1) from B08_ternary_term_eq m]
    _ ≤ 2 * ((1 : ℝ) / (2 : ℝ)^(3^m)) :=
      mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = 2 / (2 : ℝ)^(3^m) := by ring

/-- The nested integer denominators and numerator recurrence give an
explicit positive residual bounded by 3 / (2^(3^n))^2 at every index. -/
theorem B09_ternary_integer_witness (n : ℕ) :
    0 < (ternaryDenominator n : ℝ) * ternaryValue - (ternaryNumerator n : ℝ) ∧
      (ternaryDenominator n : ℝ) * ternaryValue - (ternaryNumerator n : ℝ) ≤
        3 / ((2 : ℝ)^(3^n))^2 := by
  have hq : 0 < (ternaryDenominator n : ℝ) := by
    exact_mod_cast E10_ternary_denominator_pos n
  have hpositive := E03_cofinal_support_positive_tail
    (fun _ : ℕ => 1) (lacunaryB 2 3 1 1)
    E09_ternary_denominator_pos B08_ternary_summable E09_constant_one_cofinal
  have htailpos :
      0 < ternaryValue - partialSum (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) (n + 1) :=
    hpositive (n + 1)
  have hresidual :
      (ternaryDenominator n : ℝ) * ternaryValue - (ternaryNumerator n : ℝ) =
        (ternaryDenominator n : ℝ) *
          (ternaryValue - partialSum (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) (n + 1)) := by
    rw [mul_sub, E10_ternary_prefix_clearing]
  constructor
  · rw [hresidual]
    exact mul_pos hq htailpos
  · rw [hresidual]
    let a : ℝ := (2 : ℝ)^(3^n)
    have ha2 : (2 : ℝ) ≤ a := E10_ternary_base_ge_two n
    have ha : 0 < a := by linarith
    have halgebra : (a + 1) * (2 / a^3) ≤ 3 / a^2 := by
      calc
        (a + 1) * (2 / a^3) = (2 * (a + 1)) / a^3 := by ring
        _ ≤ 3 / a^2 := by
          apply (div_le_div_iff₀ (pow_pos ha 3) (pow_pos ha 2)).2
          have hlinear : 2 * (a + 1) ≤ 3 * a := by linarith
          have hscaled := mul_le_mul_of_nonneg_right hlinear (sq_nonneg a)
          nlinarith only [hscaled]
    calc
      (ternaryDenominator n : ℝ) *
          (ternaryValue - partialSum (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) (n + 1)) ≤
        (ternaryDenominator n : ℝ) * (2 / (2 : ℝ)^(3^(n + 1))) :=
        mul_le_mul_of_nonneg_left (B09_ternary_tail_bound (n + 1)) hq.le
      _ ≤ 3 / ((2 : ℝ)^(3^n))^2 := by
        simpa only [E10_ternary_denominator_cast, b09_ternary_cube] using halgebra

/-- The concrete irrational value comes with the explicit integer witness family. -/
theorem B09_ternary_concrete_irrational_witness :
    Irrational ternaryValue ∧
      ∀ n : ℕ,
        0 < (ternaryDenominator n : ℝ) * ternaryValue - (ternaryNumerator n : ℝ) ∧
          (ternaryDenominator n : ℝ) * ternaryValue - (ternaryNumerator n : ℝ) ≤
            3 / ((2 : ℝ)^(3^n))^2 := by
  exact ⟨B08_ternary_irrational, B09_ternary_integer_witness⟩

end IrrationalityOperator.Intermediate
