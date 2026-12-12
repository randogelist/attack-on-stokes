import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AX01. The unit-interval sum in [S]

Bernoulli's inequality supplies a telescoping majorant for the terms after
the first. For integer exponents this gives the full factor `1 + Y / (p - 1)`.
-/

noncomputable section

namespace OddZetaTwoThirds.GridSum

open Finset

/-- Upper envelope on the interval with left endpoint `Y + j`. -/
def weight (Y : ℝ) (p j : ℕ) : ℝ := (Y / (Y + (j : ℝ))) ^ p

theorem weight_nonneg {Y : ℝ} (hY : 0 < Y) (p j : ℕ) : 0 ≤ weight Y p j := by
  unfold weight
  positivity

theorem le_weight {Y y : ℝ} {j : ℕ} (hY : 0 < Y) (hy : Y + (j : ℝ) ≤ y) (p : ℕ) :
    (Y / y) ^ p ≤ weight Y p j := by
  have hy₀ : 0 < y := lt_of_lt_of_le (by positivity) hy
  exact pow_le_pow_left₀ (div_pos hY hy₀).le
    (div_le_div_of_nonneg_left hY.le (by positivity) hy) p

private theorem step {Y X : ℝ} {q : ℕ} (hY : 0 < Y) (hX : 0 < X) (hq : 0 < q) :
    (Y / (X + 1)) ^ (q + 1) ≤
      Y / (q : ℝ) * ((Y / X) ^ q - (Y / (X + 1)) ^ q) := by
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hbern : 1 + (q : ℝ) * (1 / (X + 1)) ≤ (1 + 1 / X) ^ q := by
    calc
      _ ≤ 1 + (q : ℝ) * (1 / X) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hX (le_add_of_nonneg_right zero_le_one)) hq₀.le)
      _ ≤ _ := one_add_le_pow_of_two_add_nonneg (by positivity) q
  have hratio : Y / (X + 1) * (1 + 1 / X) = Y / X := by
    field_simp <;> ring
  have h := mul_le_mul_of_nonneg_left hbern
    (by positivity : 0 ≤ (Y / (X + 1)) ^ q)
  rw [← mul_pow, hratio, mul_add, mul_one] at h
  have hscale : Y / (q : ℝ) * ((q : ℝ) * (1 / (X + 1))) = Y / (X + 1) := by
    field_simp <;> ring
  calc
    _ = (Y / (X + 1)) ^ q * (Y / (q : ℝ) * ((q : ℝ) * (1 / (X + 1)))) := by
      rw [pow_succ, hscale]
    _ = Y / (q : ℝ) * ((Y / (X + 1)) ^ q * ((q : ℝ) * (1 / (X + 1)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)

private theorem sum_with_remainder {Y : ℝ} {q : ℕ} (hY : 0 < Y) (hq : 0 < q) (m : ℕ) :
    (∑ j ∈ range (m + 1), weight Y (q + 1) j) + Y / (q : ℝ) * weight Y q m ≤
      1 + Y / (q : ℝ) := by
  induction m with
  | zero => simp [weight, div_self hY.ne']
  | succ m ih =>
    have hstep : weight Y (q + 1) (m + 1) ≤
        Y / (q : ℝ) * (weight Y q m - weight Y q (m + 1)) := by
      simpa only [weight, Nat.cast_add, Nat.cast_one, ← add_assoc] using
        step hY (by positivity : 0 < Y + (m : ℝ)) hq
    rw [Nat.succ_eq_add_one, sum_range_succ]
    rw [mul_sub] at hstep
    linarith only [ih, hstep]

/-- The finite version of [S], before multiplying by the point count per interval. -/
theorem sum_weight_le_general {Y : ℝ} {p : ℕ} (hY : 0 < Y) (hp : 2 ≤ p) (m : ℕ) :
    (∑ j ∈ range m, weight Y p j) ≤ 1 + Y / ((p - 1 : ℕ) : ℝ) := by
  cases p with
  | zero => omega
  | succ q =>
    have hq : 0 < q := by omega
    rw [Nat.succ_sub_one]
    cases m with
    | zero =>
      rw [range_zero, sum_empty]
      positivity
    | succ m =>
      have hrem := mul_nonneg (by positivity : 0 ≤ Y / (q : ℝ)) (weight_nonneg hY q m)
      exact (le_add_of_nonneg_right hrem).trans (sum_with_remainder hY hq m)

theorem summable_weight {Y : ℝ} {p : ℕ} (hY : 0 < Y) (hp : 2 ≤ p) :
    Summable (weight Y p) :=
  summable_of_sum_range_le (weight_nonneg hY p) (sum_weight_le_general hY hp)

theorem tsum_weight_le_general {Y : ℝ} {p : ℕ} (hY : 0 < Y) (hp : 2 ≤ p) :
    (∑' j, weight Y p j) ≤ 1 + Y / ((p - 1 : ℕ) : ℝ) :=
  Real.tsum_le_of_sum_range_le (weight_nonneg hY p) (sum_weight_le_general hY hp)

theorem sum_weight_le {Y : ℝ} {p : ℕ} (hY : 0 < Y) (hp : 2 ≤ p)
    (hscale : Y ≤ ((p - 1 : ℕ) : ℝ)) (m : ℕ) :
    (∑ j ∈ range m, weight Y p j) ≤ 2 := by
  have hratio := (div_le_one (hY.trans_le hscale)).mpr hscale
  linarith only [sum_weight_le_general hY hp m, hratio]

theorem tsum_weight_le {Y : ℝ} {p : ℕ} (hY : 0 < Y) (hp : 2 ≤ p)
    (hscale : Y ≤ ((p - 1 : ℕ) : ℝ)) :
    (∑' j, weight Y p j) ≤ 2 :=
  Real.tsum_le_of_sum_range_le (weight_nonneg hY p) (sum_weight_le hY hp hscale)

theorem hasSum_weight {Y : ℝ} {p : ℕ} (hY : 0 < Y) (hp : 2 ≤ p)
    (hscale : Y ≤ ((p - 1 : ℕ) : ℝ)) :
    ∃ S : ℝ, HasSum (weight Y p) S ∧ S ≤ 2 :=
  ⟨_, (summable_weight hY hp).hasSum, tsum_weight_le hY hp hscale⟩

/-- Each interval contributes at most `C` times its envelope, e.g. `C = 16 r²`. -/
theorem hasSum_of_bin_bound {Y C : ℝ} {p : ℕ} {f : ℕ → ℝ}
    (hY : 0 < Y) (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hf : ∀ j, 0 ≤ f j) (hbin : ∀ j, f j ≤ C * weight Y p j) :
    ∃ S : ℝ, HasSum f S ∧ S ≤ C * (1 + Y / ((p - 1 : ℕ) : ℝ)) := by
  have hsum (m : ℕ) : (∑ j ∈ range m, f j) ≤ C * (1 + Y / ((p - 1 : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ range m, C * weight Y p j := sum_le_sum fun j _ => hbin j
      _ = C * ∑ j ∈ range m, weight Y p j := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_weight_le_general hY hp m) hC
  exact ⟨_, (summable_of_sum_range_le hf hsum).hasSum, Real.tsum_le_of_sum_range_le hf hsum⟩

end OddZetaTwoThirds.GridSum

end
