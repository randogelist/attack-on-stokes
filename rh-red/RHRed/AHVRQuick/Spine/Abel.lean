import Mathlib

/-!
A finite inversion of the varying power weight in an AHVR test.
Index i represents the integer i + 1. No limiting interchange is used.
-/

namespace RHRed.AHVRQuick

open Finset

noncomputable def abelPrefix (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), b i

theorem finiteAbel (b w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), b i * w i) =
      abelPrefix b n * w n +
      ∑ i ∈ range n, abelPrefix b i * (w i - w (i + 1)) := by
  induction n with
  | zero => simp [abelPrefix]
  | succ n ih =>
    have step : abelPrefix b (n + 1) = abelPrefix b n + b (n + 1) := by
      unfold abelPrefix
      rw [sum_range_succ]
    rw [sum_range_succ, ih, step, sum_range_succ]
    ring

private theorem cubicStep {u w v z : ℝ} (hu : 0 ≤ u) (hw : 0 < w) (hv : 0 ≤ v)
    (h : u ^ 3 * v ≤ w ^ 3 * z) :
    2 * v * (u - w) ≤ w * z - u * v := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hw)
  have hsq := mul_nonneg (mul_nonneg (sq_nonneg (u - w))
    (show 0 ≤ u + 2 * w by linarith)) hv
  linear_combination h + hsq

/-- One triangular step. Monotonicity of w³v pays for the whole earlier row. -/
theorem abelRow (b w v : ℕ → ℝ) (n : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)
    (hdec : ∀ i, w (i + 1) ≤ w i)
    (hinc : ∀ i, w i ^ 3 * v i ≤ w (i + 1) ^ 3 * v (i + 1))
    (hprev : ∀ i < n, |abelPrefix b i| ≤ 2 * C * v i)
    (htest : |∑ i ∈ range (n + 1), b i * w i| ≤ C * (w n * v n)) :
    |abelPrefix b n| ≤ 2 * C * v n := by
  have err (k : ℕ) (hk : k ≤ n) :
      |∑ i ∈ range k, abelPrefix b i * (w i - w (i + 1))| ≤ C * (w k * v k) := by
    induction k with
    | zero => simpa using mul_nonneg hC (mul_nonneg (hw 0).le (hv 0))
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      have term : |abelPrefix b k * (w k - w (k + 1))| ≤
          C * (w (k + 1) * v (k + 1) - w k * v k) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hdec k))]
        calc
          _ ≤ 2 * C * v k * (w k - w (k + 1)) :=
            mul_le_mul_of_nonneg_right (hprev k hkn) (sub_nonneg.mpr (hdec k))
          _ = C * (2 * v k * (w k - w (k + 1))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (cubicStep (hw k).le (hw (k + 1)) (hv k) (hinc k)) hC
      rw [sum_range_succ]
      apply (abs_add_le _ _).trans
      linear_combination ih hkn.le + term
  apply le_of_mul_le_mul_right _ (hw n)
  calc
    _ = |abelPrefix b n * w n| := by rw [abs_mul, abs_of_pos (hw n)]
    _ = |(∑ i ∈ range (n + 1), b i * w i) -
          ∑ i ∈ range n, abelPrefix b i * (w i - w (i + 1))| := by
      rw [finiteAbel, add_sub_cancel_right]
    _ ≤ _ := by
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      linear_combination htest + err n le_rfl

/-- Every row may have its own exponent. The finite initial segment is explicit. -/
theorem powerTestBound (b a : ℕ → ℝ) (η C : ℝ) (start : ℕ) (hC : 0 ≤ C)
    (hinit : ∀ n < start, |abelPrefix b n| ≤ 2 * C * ((n : ℝ) + 1) ^ η)
    (ha : ∀ n ≥ start, 0 ≤ a n ∧ 3 * a n ≤ η)
    (htest : ∀ n ≥ start,
      |∑ i ∈ range (n + 1), b i * ((i : ℝ) + 1) ^ (-a n)| ≤ C)
    (n : ℕ) : |abelPrefix b n| ≤ 2 * C * ((n : ℝ) + 1) ^ η := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < start
    · exact hinit n hn
    have hs := le_of_not_gt hn
    obtain ⟨ha₀, ha₁⟩ := ha n hs
    let w (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ (-a n)
    let v (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ η
    have hx (i : ℕ) : 0 < (i : ℝ) + 1 := by positivity
    have hstep (i : ℕ) : (i : ℝ) + 1 ≤ ((i + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    have hw (i : ℕ) : 0 < w i := Real.rpow_pos_of_pos (hx i) _
    have hv (i : ℕ) : 0 ≤ v i := (Real.rpow_pos_of_pos (hx i) η).le
    have hdec (i : ℕ) : w (i + 1) ≤ w i :=
      Real.rpow_le_rpow_of_nonpos (hx i) (hstep i) (neg_nonpos.mpr ha₀)
    have hm (i : ℕ) : w i ^ 3 * v i =
        ((i : ℝ) + 1) ^ (((-a n + -a n) + -a n) + η) := by
      unfold w v
      rw [pow_succ, pow_two, Real.rpow_add (hx i), Real.rpow_add (hx i),
        Real.rpow_add (hx i)]
    have hinc (i : ℕ) : w i ^ 3 * v i ≤ w (i + 1) ^ 3 * v (i + 1) := by
      rw [hm, hm]
      exact Real.rpow_le_rpow (hx i).le (hstep i) (by linarith)
    have hlarge : 1 ≤ w n * v n := by
      unfold w v
      rw [← Real.rpow_add (hx n)]
      exact Real.one_le_rpow (by simp) (by linarith)
    exact abelRow b w v n hC hw hv hdec hinc ih
      ((htest n hs).trans (le_mul_of_one_le_right hC hlarge))

end RHRed.AHVRQuick
