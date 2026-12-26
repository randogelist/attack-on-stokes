import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import LihWang.Spine.Expansion
import LihWang.Spine.Transfer
import LihWang.Spine.Rate

/-! Exact interface to the outstanding combinatorial calculations.
The expansion and every coefficient in this module use Matrix.permanent
without division by the permanent of the uniform matrix. -/
noncomputable section
namespace LihWang
open Finset
variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def variance (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j - J n i j)^2

def scale (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (J n).permanent * variance A

theorem uniform_nonneg (n : ℕ) : 0 ≤ (J n).permanent := by
  unfold Matrix.permanent
  exact sum_nonneg fun σ _ => prod_nonneg fun i _ =>
    (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)

theorem scale_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ scale A :=
  mul_nonneg (uniform_nonneg n) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem scaled_square_sum (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ∑ j, X A i j ^ 2) = (n : ℝ)^2 * variance A := by
  unfold variance
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [X_eq_scaled_sub hn, mul_pow]

theorem signed_cube_sum (hA : DS A) :
    -(∑ i, ∑ j, X A i j ^ 2) ≤ ∑ i, ∑ j, X A i j ^ 3 := by
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (X_lower hA i j) (sq_nonneg (X A i j))
  linarith only [h]

/-- These three statements about the concrete coefficients are inputs.
They are separated from the algebraic transfer in this precompile. -/
structure CycleInput (A : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop where
  quadratic : 2 * ((n : ℝ) - 1) * coeff A 2 = (n : ℝ) * scale A
  cubic : 3 * (n : ℝ) * ((n : ℝ)-1) * ((n : ℝ)-2) * coeff A 3 =
    2 * (J n).permanent * (∑ i, ∑ j, X A i j ^ 3)
  weighted : ∀ k : ℕ, 3 ≤ k → k ≤ r →
    |coeff A k| * ((k.factorial : ℝ) * (n : ℝ) *
      ((n : ℝ) - (r : ℝ) + 1)^(k-2)) ≤
      coeff A 2 * ((r : ℝ)-1)^(k-2) *
        (derangementWeight (r : ℝ) k * derangementWeight (2*(n : ℝ)/(r : ℝ)) k)

theorem quadratic_lower (hn : 64 ≤ (n : ℝ)) (H : CycleInput A r) :
    0 ≤ coeff A 2 ∧ scale A ≤ 2 * coeff A 2 := by
  have ha := scale_nonneg A
  have hpos : 0 < 2 * ((n : ℝ)-1) := by linarith
  have h2 : 0 ≤ coeff A 2 := by
    refine nonneg_of_mul_nonneg_right ?_ hpos
    rw [H.quadratic]
    exact mul_nonneg (Nat.cast_nonneg _) ha
  refine ⟨h2, le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) by linarith)⟩
  linarith only [H.quadratic, h2]

theorem cubic_lower (hn : 64 ≤ (n : ℝ)) (hA : DS A) (H : CycleInput A r) :
    -4 * coeff A 2 ≤ 186 * coeff A 3 := by
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hc := signed_cube_sum hA
  rw [scaled_square_sum hn1] at hc
  have hm := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 2 * (J n).permanent from mul_nonneg (by norm_num) (uniform_nonneg n))
  have hs : -4 * coeff A 2 ≤ 3 * ((n : ℝ)-2) * coeff A 3 := by
    have hpos : 0 < (n : ℝ) * ((n : ℝ)-1) :=
      mul_pos (by linarith) (by linarith)
    have hq := congrArg (fun x : ℝ => (n : ℝ) * x) H.quadratic
    dsimp only [scale] at hq
    refine le_of_mul_le_mul_left ?_ hpos
    linarith only [H.cubic, hm, hq]
  rcases le_total 0 (coeff A 3) with hp | hp
  · linarith only [hp, (quadratic_lower hn H).1]
  · exact hs.trans (mul_le_mul_of_nonpos_right (by linarith) hp)

theorem geometric_of_cycles {m q : ℝ}
    (hr : 2 ≤ r) (hs : RowSupport A r) (H : CycleInput A r)
    (hm : 16 ≤ m) (hn : m * (r : ℝ)^2 ≤ (n : ℝ))
    (hq : 0 ≤ q) (hc : 2 * (15/8 : ℝ)^2 ≤ q^2 * m) :
    Geometric (coeff A) q := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' := (mul_le_mul_of_nonneg_right hm (sq_nonneg (r : ℝ))).trans hn
  have hn64 : 64 ≤ (n : ℝ) := by nlinarith only [hn', hr', sq_nonneg ((r : ℝ)-2)]
  have ha := (quadratic_lower hn64 H).1
  have hrate := rate_bound hr' hm hn hq hc
  intro j
  by_cases hk : j+3 ≤ r
  · have hkr : ((j+3 : ℕ) : ℝ) ≤ r := by exact_mod_cast hk
    exact weighted_to_geometric (k := j+3) (by omega) hkr hn' ha hrate
      (H.weighted _ (by omega) hk)
  · rw [coeff_vanish hs (lt_of_not_ge hk)]
    rw [abs_zero]
    positivity

theorem gap_identity (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (1-t) * (J n).permanent + t * A.permanent - line A t =
      t * (1-t) * bracket (coeff A) n t := by
  have h := polyGap n (coeff A) t
  rw [← line_eq_sum A 0, ← line_eq_sum A 1, ← line_eq_sum A t, line_zero, line_one] at h
  exact h

end LihWang
end
