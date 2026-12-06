import Intermediate.Edge11
import Intermediate.Bridge10
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith

/-! B11 joins the exact integer prefixes from E11 to the convergent,
irrational cubic family from B10. Every base b >= 2 has explicit positive
residuals of integer linear forms with an all-index upper bound.
Native build evidence is separate from this source. -/

namespace IrrationalityOperator.Intermediate

open BigOperators

private theorem b11_cubic_cube (b j : ℕ) :
    (b : ℝ)^(3^(j + 1)) = ((b : ℝ)^(3^j))^3 := by
  rw [pow_succ (3 : ℕ) j, pow_mul]

private theorem b11_cubic_term_ratio (b j : ℕ) (hb : 2 ≤ b) :
    seriesTerm (fun _ : ℕ => 1) (lacunaryB b 3 1 1) (j + 1) ≤
      (1/2 : ℝ) * seriesTerm (fun _ : ℕ => 1) (lacunaryB b 3 1 1) j := by
  let a : ℝ := (b : ℝ)^(3^j)
  have ha2 : (2 : ℝ) ≤ a := E11_cubic_base_ge_two b j hb
  have ha : 0 < a := by linarith
  have hsquare : (4 : ℝ) ≤ a^2 := by nlinarith [sq_nonneg (a - 2)]
  have hscaled := mul_le_mul_of_nonneg_right hsquare ha.le
  have hden : 2 * (a + 1) ≤ a^3 + 1 := by
    nlinarith only [hscaled, ha2]
  rw [B10_cubic_term_eq b (j + 1), B10_cubic_term_eq b j, b11_cubic_cube b j]
  change (1 : ℝ) / (a^3 + 1) ≤ (1/2 : ℝ) * (1 / (a + 1))
  calc
    (1 : ℝ) / (a^3 + 1) ≤ 1 / (2 * (a + 1)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < a^3 + 1)
        (by positivity : 0 < 2 * (a + 1))).2
      simpa only [one_mul] using hden
    _ = (1/2 : ℝ) * (1 / (a + 1)) := by
      field_simp [show a + 1 ≠ 0 by linarith]
      <;> ring

private theorem b11_partialSum_eq_sum (A B : ℕ → ℕ) (n : ℕ) :
    partialSum A B n = ∑ j ∈ Finset.range n, seriesTerm A B j := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp only [partialSum, Finset.sum_range_succ, ih]

/-- Every cubic-family tail has an explicit bound with no eventual cutoff. -/
theorem B11_cubic_tail_bound (b m : ℕ) (hb : 2 ≤ b) :
    cubicValue b - partialSum (fun _ : ℕ => 1) (lacunaryB b 3 1 1) m ≤
      2 / (b : ℝ)^(3^m) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  let f : ℕ → ℝ := seriesTerm (fun _ : ℕ => 1) (lacunaryB b 3 1 1)
  have hgeom (k : ℕ) : f (k + m) ≤ (1/2 : ℝ)^k * f m := by
    have hk := le_geom (u := fun i : ℕ => f (i + m))
      (c := (1/2 : ℝ)) (by norm_num) k (by
        intro i hi
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using b11_cubic_term_ratio b (i + m) hb)
    simpa only [Nat.zero_add] using hk
  have ht : Summable (fun k : ℕ => f (k + m)) :=
    (summable_nat_add_iff m).2 (B10_cubic_summable b hb)
  have hsum : (∑' k : ℕ, f (k + m)) ≤ 2 * f m := by
    exact hasSum_le hgeom ht.hasSum (hasSum_geometric_two.mul_right (f m))
  have hsplit :
      partialSum (fun _ : ℕ => 1) (lacunaryB b 3 1 1) m +
          (∑' k : ℕ, f (k + m)) = cubicValue b := by
    simpa only [b11_partialSum_eq_sum, cubicValue, seriesValue] using
      (B10_cubic_summable b hb).sum_add_tsum_nat_add m
  have hmono : (1 : ℝ) / ((b : ℝ)^(3^m) + 1) ≤
      1 / (b : ℝ)^(3^m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith
  calc
    cubicValue b - partialSum (fun _ : ℕ => 1) (lacunaryB b 3 1 1) m =
        ∑' k : ℕ, f (k + m) := by linarith only [hsplit]
    _ ≤ 2 * f m := hsum
    _ = 2 * ((1 : ℝ) / ((b : ℝ)^(3^m) + 1)) := by
      rw [show f m = (1 : ℝ) / ((b : ℝ)^(3^m) + 1) from B10_cubic_term_eq b m]
    _ ≤ 2 * ((1 : ℝ) / (b : ℝ)^(3^m)) :=
      mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = 2 / (b : ℝ)^(3^m) := by ring

/-- Every cubic-family member has a positive integer-coefficient residual
bounded by 3 / (b^(3^n))^2 at every index. -/
theorem B11_cubic_integer_witness (b n : ℕ) (hb : 2 ≤ b) :
    0 < (cubicDenominator b n : ℝ) * cubicValue b - (cubicNumerator b n : ℝ) ∧
      (cubicDenominator b n : ℝ) * cubicValue b - (cubicNumerator b n : ℝ) ≤
        3 / ((b : ℝ)^(3^n))^2 := by
  have hq : 0 < (cubicDenominator b n : ℝ) := by
    exact_mod_cast E11_cubic_denominator_pos b n hb
  have hpositive := E03_cofinal_support_positive_tail
    (fun _ : ℕ => 1) (lacunaryB b 3 1 1)
    (B10_cubic_denominator_pos b) (B10_cubic_summable b hb) E09_constant_one_cofinal
  have htailpos :
      0 < cubicValue b - partialSum (fun _ : ℕ => 1) (lacunaryB b 3 1 1) (n + 1) :=
    hpositive (n + 1)
  have hresidual :
      (cubicDenominator b n : ℝ) * cubicValue b - (cubicNumerator b n : ℝ) =
        (cubicDenominator b n : ℝ) *
          (cubicValue b - partialSum (fun _ : ℕ => 1) (lacunaryB b 3 1 1) (n + 1)) := by
    rw [mul_sub, E11_cubic_prefix_clearing b n hb]
  constructor
  · rw [hresidual]
    exact mul_pos hq htailpos
  · rw [hresidual]
    let a : ℝ := (b : ℝ)^(3^n)
    have ha2 : (2 : ℝ) ≤ a := E11_cubic_base_ge_two b n hb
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
      (cubicDenominator b n : ℝ) *
          (cubicValue b - partialSum (fun _ : ℕ => 1) (lacunaryB b 3 1 1) (n + 1)) ≤
        (cubicDenominator b n : ℝ) * (2 / (b : ℝ)^(3^(n + 1))) :=
        mul_le_mul_of_nonneg_left (B11_cubic_tail_bound b (n + 1) hb) hq.le
      _ ≤ 3 / ((b : ℝ)^(3^n))^2 := by
        simpa only [E11_cubic_denominator_cast, b11_cubic_cube] using halgebra

/-- Each integer base b >= 2 gives an irrational value and explicit integer witnesses. -/
theorem B11_cubic_irrational_witness (b : ℕ) (hb : 2 ≤ b) :
    Irrational (cubicValue b) ∧
      ∀ n : ℕ,
        0 < (cubicDenominator b n : ℝ) * cubicValue b - (cubicNumerator b n : ℝ) ∧
          (cubicDenominator b n : ℝ) * cubicValue b - (cubicNumerator b n : ℝ) ≤
            3 / ((b : ℝ)^(3^n))^2 := by
  exact ⟨B10_cubic_irrational b hb, fun n => B11_cubic_integer_witness b n hb⟩

end IrrationalityOperator.Intermediate
