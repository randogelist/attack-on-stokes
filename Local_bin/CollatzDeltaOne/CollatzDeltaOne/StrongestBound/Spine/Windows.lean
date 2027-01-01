import Mathlib

/-!
Finite algebra for the common seed population and lift bounds.
The weights can split a tied boundary cell. The population-specific
noise, initial mean, upper prices and coarse routing bounds are inputs.
-/

namespace CollatzDeltaOne.StrongestBound

open Finset

variable {ι : Type*}

/-- Integral of the inverse failure odds on a finite weighted tail. -/
noncomputable def tailCost (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (1 / x i - 1)

/-- Contribution of one upper price to the lower bound in (R4.1).
Taking the largest of the finitely many prices is valid pointwise. -/
noncomputable def tailRequirement (M T A B t E v σ : ℝ) : ℝ :=
  (max 0 (M - T - B - (A - T) * t - E / v)) ^ 2 / σ ^ 2

private theorem penalty_step {x l X R y μ T : ℝ} (hx : 0 < x)
    (hl : 0 < l) (hr : 0 ≤ R)
    (hy : y = 0 ∨ (y = 1 / x ∧ μ + X - R ≤ T)) :
    y * (μ - T) ≤ l * X ^ 2 + (1 - y) ^ 2 / (4 * l) - X + R / x := by
  have hsq : (1 - y) * X - l * X ^ 2 ≤ (1 - y) ^ 2 / (4 * l) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hl)).mpr
    linear_combination sq_nonneg (2 * l * X - (1 - y))
  rcases hy with he | ⟨he, hbad⟩
  · rw [he] at hsq ⊢
    linear_combination hsq + div_nonneg hr hx.le
  · have hypos : 0 ≤ y := by
      rw [he]
      exact div_nonneg (by norm_num) hx.le
    have hbad' := mul_le_mul_of_nonneg_left hbad hypos
    have heq : y * R = R / x := by rw [he]; ring
    linear_combination hsq + hbad' + heq

/-- Single-cell estimate used by `joint_tail_bound`. Use the normalized
indicator `y` equal to `1 / x` on failed lifts and zero elsewhere.
Its weighted mean is one because the failed lifts have total mass `x`. -/
theorem failure_cell_bound (s : Finset ι) (w X R y : ι → ℝ)
    {x μ T e r l : ℝ} (hx : 0 < x) (hl : 0 < l)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hR : ∀ i ∈ s, 0 ≤ R i)
    (hy : ∀ i ∈ s, y i = 0 ∨ (y i = 1 / x ∧ μ + X i - R i ≤ T))
    (hmass : ∑ i ∈ s, w i = 1) (hunit : ∑ i ∈ s, w i * y i = 1)
    (hcentred : ∑ i ∈ s, w i * X i = 0)
    (hnoise : ∑ i ∈ s, w i * X i ^ 2 ≤ e)
    (hreserve : ∑ i ∈ s, w i * R i ≤ r) :
    μ ≤ T + (1 / x - 1) / (4 * l) + l * e + r / x := by
  have hsq : (∑ i ∈ s, w i * (1 - y i) ^ 2) = 1 / x - 1 := by
    calc
      _ = ∑ i ∈ s, (w i + (1 / x - 2) * (w i * y i)) := by
        refine sum_congr rfl fun i hi => ?_
        rcases hy i hi with he | ⟨he, _⟩ <;> rw [he] <;> ring
      _ = 1 / x - 1 := by
        rw [sum_add_distrib, ← Finset.mul_sum, hmass, hunit]
        ring
  have htotal : μ - T ≤ l * (∑ i ∈ s, w i * X i ^ 2) +
      (∑ i ∈ s, w i * (1 - y i) ^ 2) / (4 * l) -
      (∑ i ∈ s, w i * X i) + (∑ i ∈ s, w i * R i) / x := by
    calc
      μ - T = ∑ i ∈ s, w i * y i * (μ - T) := by
        rw [← Finset.sum_mul, hunit, one_mul]
      _ ≤ _ := by
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div,
            ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        refine (mul_le_mul_of_nonneg_left
          (penalty_step hx hl (hR i hi) (hy i hi)) (hw i hi)).trans_eq ?_
        ring
  rw [hsq, hcentred] at htotal
  linarith only [htotal, mul_le_mul_of_nonneg_left hnoise hl.le,
    div_le_div_of_nonneg_right hreserve hx.le]

/-- The quadratic dual estimate, avoiding an infimum or a separate
approximation argument at zero variance cost. -/
theorem dual_square_bound {g V b : ℝ} (hb : 0 < b) (hV : 0 ≤ V)
    (h : ∀ l : ℝ, 0 < l → g ≤ l * b + V / (4 * l)) :
    (max 0 g) ^ 2 / b ≤ V := by
  rcases le_or_gt g 0 with hg | hg
  · simpa [max_eq_left hg] using hV
  rw [max_eq_right hg.le]
  let l := g / (2 * b)
  have hl : 0 < l := div_pos hg (mul_pos (by norm_num) hb)
  have he : l * b = g / 2 := by
    dsimp [l]
    field_simp <;> ring
  have hg' : g / 2 ≤ V / (4 * l) := by
    linarith only [h l hl, he]
  calc
    g ^ 2 / b = g / 2 * (4 * l) := by
      dsimp [l]
      field_simp <;> ring
    _ ≤ V := (le_div_iff₀ (mul_pos (by norm_num) hl)).mp hg'

/-- Finite form of (R4.1). On a tail of mass `1 - t`, `x` gives the
failure fraction, `μ` the mean and `e, r` the noise and reserve.
`hmean` already includes the upper price on the first mass `t`.
`hcell` is the pointwise seed estimate with penalty `l`. -/
theorem joint_tail_bound (s : Finset ι) (w x μ e r : ι → ℝ)
    {M T A B t E v σ : ℝ}
    (hv : 0 < v) (hσ : 0 < σ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, v ≤ x i ∧ x i ≤ 1)
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (hmass : ∑ i ∈ s, w i = 1 - t)
    (hmean : M ≤ A * t + B + ∑ i ∈ s, w i * μ i)
    (hnoise : ∑ i ∈ s, w i * e i ≤ σ ^ 2)
    (hreserve : ∑ i ∈ s, w i * r i ≤ E)
    (hcell : ∀ l : ℝ, 0 < l → ∀ i ∈ s,
      μ i ≤ T + (1 / x i - 1) / (4 * l) + l * e i + r i / x i) :
    tailRequirement M T A B t E v σ ≤ tailCost s w x := by
  have hV : 0 ≤ tailCost s w x := by
    unfold tailCost
    refine sum_nonneg fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr ?_)
    apply (le_div_iff₀ (hv.trans_le (hx i hi).1)).mpr
    simpa using (hx i hi).2
  unfold tailRequirement
  refine dual_square_bound (pow_pos hσ 2) hV ?_
  intro l hl
  have hsum : (∑ i ∈ s, w i * μ i) ≤
      T * (1 - t) + tailCost s w x / (4 * l) +
        l * (∑ i ∈ s, w i * e i) + (∑ i ∈ s, w i * r i) / v := by
    unfold tailCost
    rw [← hmass, Finset.mul_sum, Finset.sum_div, Finset.mul_sum,
        Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hrx : r i / x i ≤ r i / v :=
      div_le_div_of_nonneg_left (hr i hi) hv (hx i hi).1
    calc
      w i * μ i ≤ w i * (T + (1 / x i - 1) / (4 * l) + l * e i + r i / v) :=
        mul_le_mul_of_nonneg_left ((hcell l hl i hi).trans
          (add_le_add le_rfl hrx)) (hw i hi)
      _ = T * w i + w i * (1 / x i - 1) / (4 * l) +
          l * (w i * e i) + w i * r i / v := by ring
  have he := mul_le_mul_of_nonneg_left hnoise hl.le
  have hr' := div_le_div_of_nonneg_right hreserve hv.le
  linear_combination hmean + hsum + he + hr'

/-- Upper cost for the part of a tail on which failure is at least `L`. -/
theorem tail_band_upper (s : Finset ι) (w x : ι → ℝ) {L : ℝ}
    (hL : 0 < L) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, L ≤ x i) :
    tailCost s w x ≤ (∑ i ∈ s, w i) * (1 / L - 1) := by
  unfold tailCost
  rw [Finset.sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
  have hr := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hL (hx i hi)
  linarith only [hr]

/-- Rank cap with `a` the distance to the next marked rank and `Z`
an upper cost beyond that rank. For the unmarked bound use `Z = 0`. -/
theorem marked_rank_cap {x v a C Z : ℝ} (hv : 0 < v) (ha : 0 < a)
    (hx : x ≤ 1) (h : v ≤ x → C ≤ a * (1 / x - 1) + Z) :
    x ≤ max v (a / (a + max 0 (C - Z))) := by
  rcases le_total x v with hsmall | hlarge
  · exact hsmall.trans (le_max_left _ _)
  have hp := hv.trans_le hlarge
  have hbase : a ≤ a / x := (le_div_iff₀ hp).mpr (by
    simpa using mul_le_mul_of_nonneg_left hx ha.le)
  have hneed : C - Z ≤ a / x - a := by
    calc
      C - Z ≤ a * (1 / x - 1) := by linarith only [h hlarge]
      _ = a / x - a := by ring
  have hmax := max_le (sub_nonneg.mpr hbase) hneed
  have hden : 0 < a + max 0 (C - Z) := add_pos_of_pos_of_nonneg ha (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  apply (le_div_iff₀ hden).mpr
  rw [mul_comm]
  apply (le_div_iff₀ hp).mp
  linarith only [hmax]

/-- The total weight of boxes whose minimal lift failure exceeds `u`.
The strict comparison includes ties among the successful boxes. -/
noncomputable def liftTail (s : Finset ι) (w z : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ s, if u < z j then w j else 0

private theorem pointwise_ladder (X : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    min (X n) z ≤ X 0 + ∑ i ∈ range n, if X i < z then X (i+1) - X i else 0 := by
  induction n with
  | zero => simpa using min_le_left (X 0) z
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : X n < z
    · rw [if_pos h]
      rw [min_eq_left h.le] at ih
      linarith only [ih, min_le_left (X (n+1)) z]
    · rw [if_neg h, add_zero]
      rw [min_eq_right (le_of_not_gt h)] at ih
      exact (min_le_right _ _).trans ih

/-- Finite threshold integration in (R4.2). Take `z` to be the least
failure fraction available on each coarse box, with default 1.
Index the 195 thresholds from zero, followed by `X 195 = 1`. -/
theorem lift_ladder_bound (s : Finset ι) (w z : ι → ℝ)
    (n : ℕ) (X R : ℕ → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hmass : ∑ j ∈ s, w j = 1) (hend : ∀ j ∈ s, z j ≤ X n)
    (hmono : ∀ i < n, X i ≤ X (i+1))
    (hroute : ∀ i < n, liftTail s w z (X i) ≤ R i) :
    (∑ j ∈ s, w j * z j) ≤ X 0 + ∑ i ∈ range n, (X (i+1) - X i) * R i := by
  calc
    (∑ j ∈ s, w j * z j) ≤ ∑ j ∈ s, (w j * X 0 +
        ∑ i ∈ range n, (X (i+1) - X i) * (if X i < z j then w j else 0)) := by
      refine sum_le_sum fun j hj => ?_
      have h := pointwise_ladder X (z j) n
      rw [min_eq_right (hend j hj)] at h
      refine (mul_le_mul_of_nonneg_left h (hw j hj)).trans_eq ?_
      rw [mul_add, Finset.mul_sum]
      refine congrArg (fun r : ℝ => w j * X 0 + r) ?_
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : X i < z j <;> simp [hi, mul_comm]
    _ = X 0 + ∑ i ∈ range n, (X (i+1) - X i) * liftTail s w z (X i) := by
      rw [sum_add_distrib, ← Finset.sum_mul, hmass, one_mul, Finset.sum_comm]
      simp only [liftTail, Finset.mul_sum]
    _ ≤ X 0 + ∑ i ∈ range n, (X (i+1) - X i) * R i := by
      refine add_le_add le_rfl (sum_le_sum ?_)
      intro i hi
      exact mul_le_mul_of_nonneg_left (hroute i (mem_range.mp hi))
        (sub_nonneg.mpr (hmono i (mem_range.mp hi)))

end CollatzDeltaOne.StrongestBound
