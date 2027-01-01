import Mathlib

/-!
# Five smoothed row estimates

The inputs are scalar estimates at the five selected thresholds. The
probability estimates that supply them are separate obligations.
The first input `f` already includes the initial error allowance.
-/

namespace CollatzDeltaOne.StrongestBound
noncomputable section

/-- The first through fifth smoothed averages and their local comparisons.
The coefficients include any threshold rescaling on the respective rows. -/
structure FiveRowData (f c₁ c₂ c₃ c₄ c₅ : ℝ) where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  m₄ : ℝ
  m₅ : ℝ
  nn₁ : 0 ≤ m₁
  nn₂ : 0 ≤ m₂
  nn₃ : 0 ≤ m₃
  nn₄ : 0 ≤ m₄
  coeff₂ : 0 ≤ c₂
  coeff₃ : 0 ≤ c₃
  coeff₄ : 0 ≤ c₄
  coeff₅ : 0 ≤ c₅
  step₁ : m₁ ≤ c₁ * f ^ 2
  step₂ : m₂ ≤ c₂ * m₁ ^ 2
  step₃ : m₃ ≤ c₃ * m₂ ^ 2
  step₄ : m₄ ≤ c₄ * m₃ ^ 2
  step₅ : m₅ ≤ c₅ * m₄ ^ 2

/-- Monomial before the threshold penalties are collected. -/
def rowPrice (f b₁ b₂ b₃ b₄ b₅ : ℝ) : ℝ :=
  f ^ 32 * b₁ ^ 16 * b₂ ^ 8 * b₃ ^ 4 * b₄ ^ 2 * b₅

theorem fiveRows {f b₁ b₂ b₃ b₄ b₅ : ℝ}
    (r : FiveRowData f b₁ b₂ b₃ b₄ b₅) :
    r.m₅ ≤ rowPrice f b₁ b₂ b₃ b₄ b₅ := by
  have h₂ := r.step₂.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.nn₁ r.step₁ 2) r.coeff₂)
  have h₃ := r.step₃.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.nn₂ h₂ 2) r.coeff₃)
  have h₄ := r.step₄.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.nn₃ h₃ 2) r.coeff₄)
  have h₅ := r.step₅.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.nn₄ h₄ 2) r.coeff₅)
  refine h₅.trans_eq ?_
  unfold rowPrice
  ring

/-- Jensen for the positive part of the affine loss, with normalized
finite source weights. The division is common to all tickets. -/
theorem weightedRowJensen {ι : Type*} (I : Finset ι) (w y : ι → ℝ) (s : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (h1 : ∑ i ∈ I, w i = 1) :
    max 0 (1 - (∑ i ∈ I, w i * y i) / s) ≤
      ∑ i ∈ I, w i * max 0 (1 - y i / s) := by
  refine max_le ?_ ?_
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (le_max_left _ _)
  · calc
      1 - (∑ i ∈ I, w i * y i) / s = ∑ i ∈ I, w i * (1 - y i / s) := by
        simp only [div_eq_mul_inv, mul_sub, mul_one, Finset.sum_sub_distrib,
          h1, Finset.sum_mul, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i hi)

/-- Pass a ticket bound to the single mean that appears in the row theorem. -/
theorem ticketRowLower {ι : Type*} (I : Finset ι) (w y : ι → ℝ) (s : ℝ)
    {D μ m : ℝ} (hD : 0 ≤ D)
    (hw : ∀ i ∈ I, 0 ≤ w i) (h1 : ∑ i ∈ I, w i = 1)
    (hμ : μ = ∑ i ∈ I, w i * y i)
    (hcap : D * (∑ i ∈ I, w i * max 0 (1 - y i / s)) ≤ m) :
    D * max 0 (1 - μ / s) ≤ m := by
  rw [hμ]
  exact (mul_le_mul_of_nonneg_left (weightedRowJensen I w y s hw h1) hD).trans hcap

/-- Convert a simultaneous lower and upper bound on the final average
to the power of the ticket mean needed in the weighted source estimate. -/
theorem rowMeanPower {D s μ ρ m : ℝ}
    (hD : 0 < D) (hs : 0 < s) (hr : ρ ≤ 1)
    (hj : D * max 0 (1 - μ / s) ≤ m) (hm : m ≤ D * ρ) :
    s ^ 33 * (1 - ρ) ^ 33 ≤ μ ^ 33 := by
  have h : max 0 (1 - μ / s) ≤ ρ :=
    le_of_mul_le_mul_left (hj.trans hm) hD
  have h' : 1 - μ / s ≤ ρ := (le_max_right _ _).trans h
  have h'' : 1 - ρ ≤ μ / s := by linarith only [h']
  have hb : (1 - ρ) * s ≤ μ := (le_div_iff₀ hs).mp h''
  calc
    s ^ 33 * (1 - ρ) ^ 33 = ((1 - ρ) * s) ^ 33 := by rw [mul_pow, mul_comm]
    _ ≤ μ ^ 33 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr) hs.le) hb 33

/-- The fixed route pays the threshold penalty only on rows two to five.
Here `s` is the final threshold and `L` is the inverse product of the
four crossing charges. -/
theorem fixedRows {f b₁ b₂ b₃ b₄ b₅ κ D ρ s μ L : ℝ}
    (r : FiveRowData f b₁ (b₂ / κ) (b₃ / κ) (b₄ / κ) (b₅ / κ))
    (hk : 0 < κ) (hD : 0 < D) (hs : 0 < s) (hr : ρ ≤ 1)
    (hc : rowPrice f b₁ b₂ b₃ b₄ b₅ ≤ D * ρ * κ ^ 15)
    (hj : D * max 0 (1 - μ / s) ≤ r.m₅)
    (hscale : s ^ 33 = κ ^ 132 * L) :
    κ ^ 132 * (1 - ρ) ^ 33 * L ≤ μ ^ 33 := by
  have hm : r.m₅ ≤ D * ρ := by
    refine (fiveRows r).trans ?_
    calc
      rowPrice f b₁ (b₂ / κ) (b₃ / κ) (b₄ / κ) (b₅ / κ)
          = rowPrice f b₁ b₂ b₃ b₄ b₅ / κ ^ 15 := by
            unfold rowPrice
            field_simp [hk.ne'] <;> ring
      _ ≤ D * ρ := (div_le_iff₀ (pow_pos hk 15)).mpr hc
  calc
    κ ^ 132 * (1 - ρ) ^ 33 * L = s ^ 33 * (1 - ρ) ^ 33 := by
      rw [hscale, mul_right_comm]
    _ ≤ μ ^ 33 := rowMeanPower hD hs hr hj hm

/-- Adaptive routes pay on all five rows. Use the blended failure plus
the initial allowance as `f` and the smoothed average on each row.
The scale hypothesis records the product of crossing charges, without
requiring real 33rd roots in the arithmetic comparison. -/
theorem adaptiveRows {f b₁ b₂ b₃ b₄ b₅ κ D ρ s μ L : ℝ}
    (r : FiveRowData f (b₁ / κ) (b₂ / κ) (b₃ / κ) (b₄ / κ) (b₅ / κ))
    (hk : 0 < κ) (hD : 0 < D) (hs : 0 < s) (hr : ρ ≤ 1)
    (hc : rowPrice f b₁ b₂ b₃ b₄ b₅ ≤ D * ρ * κ ^ 31)
    (hj : D * max 0 (1 - μ / s) ≤ r.m₅)
    (hscale : s ^ 33 = κ ^ 165 * L) :
    κ ^ 165 * (1 - ρ) ^ 33 * L ≤ μ ^ 33 := by
  have hm : r.m₅ ≤ D * ρ := by
    refine (fiveRows r).trans ?_
    calc
      rowPrice f (b₁ / κ) (b₂ / κ) (b₃ / κ) (b₄ / κ) (b₅ / κ)
          = rowPrice f b₁ b₂ b₃ b₄ b₅ / κ ^ 31 := by
            unfold rowPrice
            field_simp [hk.ne'] <;> ring
      _ ≤ D * ρ := (div_le_iff₀ (pow_pos hk 31)).mpr hc
  calc
    κ ^ 165 * (1 - ρ) ^ 33 * L = s ^ 33 * (1 - ρ) ^ 33 := by
      rw [hscale, mul_right_comm]
    _ ≤ μ ^ 33 := rowMeanPower hD hs hr hj hm

end
end CollatzDeltaOne.StrongestBound
