import Mathlib
import CollatzDeltaOne.Spine.Statement

/-!
The last averaging argument of NC120. Two instances of NC113 suffice
at rank Q. A tangent bound for the square root avoids the 16-step table.
The two analytic inequalities are explicit in Comparison below.
-/

namespace CollatzDeltaOne.Reserve

open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def a (x : ℝ) : ℝ := ((x - 7 / 2)^2 - 100) / 14

def fine (x : ℝ) : ℝ :=
  29000 * Real.sqrt (Real.sqrt x) * Real.sqrt (a x) * Real.exp (x / 2 - a x)

def coarse (x : ℝ) : ℝ :=
  2000000 * Real.sqrt (x * a x) * Real.exp (3 * x / 4 - a x)

def x₀ : ℝ := 40 * Real.log 2

theorem x₀_bounds : 693/25 ≤ x₀ ∧ x₀ ≤ 28 := by
  unfold x₀
  constructor
  · linarith only [Real.log_two_gt_d9]
  · linarith only [Real.log_two_lt_d9]

private theorem exp_bound (n : ℕ) : (27 / 10 : ℝ)^n ≤ Real.exp (n : ℝ) := by
  have hh : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) hh n
  rw [← Real.exp_nat_mul, mul_one] at h
  exact h

private theorem fine_exp {v : ℝ} (hv : v ≤ -(20 + 1/2)) :
    Real.exp v ≤ (1 : ℝ) / 600000000 := by
  have h₁ : (27/10 : ℝ)^20 ≤ Real.exp 20 := by
    simpa using exp_bound 20
  have h₂ : (3/2 : ℝ) ≤ Real.exp (1/2) := by
    linarith only [Real.add_one_le_exp (1/2)]
  have he : (600000000 : ℝ) ≤ Real.exp (20 + 1/2) := by
    rw [Real.exp_add]
    exact le_trans (by norm_num : (600000000 : ℝ) ≤ (27/10 : ℝ)^20 * (3/2))
      (mul_le_mul h₁ h₂ (by norm_num) (Real.exp_pos _).le)
  refine (Real.exp_le_exp.mpr hv).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

private theorem coarse_exp {v : ℝ} (hv : v ≤ -13) :
    Real.exp v ≤ (1 : ℝ) / 400000 := by
  have h : (27/10 : ℝ)^13 ≤ Real.exp 13 := by
    simpa using exp_bound 13
  have he : (400000 : ℝ) ≤ Real.exp 13 :=
    (by norm_num : (400000 : ℝ) ≤ (27/10 : ℝ)^13).trans h
  refine (Real.exp_le_exp.mpr hv).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

private theorem a_bounds {x : ℝ} (hl : 55/2 ≤ x) (hu : x ≤ 28) :
    34 ≤ a x ∧ a x ≤ 36 := by
  have hl' : (24 : ℝ)^2 ≤ (x - 7/2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hl]) _
  have hu' : (x - 7/2)^2 ≤ (49/2 : ℝ)^2 :=
    pow_le_pow_left₀ (by linarith only [hl]) (by linarith only [hu]) _
  unfold a
  constructor
  · linarith only [hl']
  · linarith only [hu']

theorem fine_bound {x : ℝ} (hl : 693/25 ≤ x) (hu : x ≤ 28) :
    fine x ≤ 1/1000 := by
  have hl' : (1211/50 : ℝ)^2 ≤ (x - 7/2)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hl]) _
  have ha : 69/2 ≤ a x := by unfold a; linarith only [hl']
  have hb := (a_bounds (by linarith only [hl] : 55/2 ≤ x) hu).2
  have he := fine_exp (show x/2 - a x ≤ -(20 + 1/2) by linarith only [ha, hu])
  have hs : Real.sqrt x ≤ 9 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  have hq : Real.sqrt (Real.sqrt x) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hs]⟩
  have hr : Real.sqrt (a x) ≤ 6 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hb]⟩
  unfold fine
  calc
    _ ≤ 29000 * (3 : ℝ) * 6 * (1 / 600000000) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num))
        hr (Real.sqrt_nonneg _) (by norm_num)) he (Real.exp_pos _).le (by norm_num)
    _ ≤ 1/1000 := by norm_num

theorem coarse_bound {x : ℝ} (hl : 55/2 ≤ x) (hu : x ≤ 28) :
    coarse x ≤ 200 := by
  obtain ⟨ha,hb⟩ := a_bounds hl hu
  have he := coarse_exp (show 3*x/4 - a x ≤ -13 by linarith only [ha, hu])
  have ht := mul_le_mul hu hb (by linarith only [ha]) (by norm_num)
  have hs : Real.sqrt (x * a x) ≤ 32 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht]⟩
  unfold coarse
  calc
    _ ≤ 2000000 * (32 : ℝ) * (1 / 400000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) he
        (Real.exp_pos _).le (by norm_num)
    _ ≤ 200 := by norm_num

/-- At one endpoint, g is G⁰_Q, b is Γ₀ and e is E(x₀ − .22).
These two inequalities are the relevant one-sided parts of NC113. -/
def Comparison (g b e : ℝ) : Prop :=
  0 ≤ b ∧ 0 ≤ e ∧
  g - b ≤ fine x₀ * Real.sqrt e + 1 / 10^30 ∧
  e - b ≤ coarse (x₀ - 11/50) + 1 / 10^30

theorem comparison_linear {g b e : ℝ} (h : Comparison g b e) :
    10000 * g ≤ 10001 * b + 160 := by
  obtain ⟨hb,he,hg,ht⟩ := h
  obtain ⟨hl,hu⟩ := x₀_bounds
  have hd := mul_le_mul_of_nonneg_right (fine_bound hl hu) (Real.sqrt_nonneg e)
  have hc : coarse (x₀ - 11/50) ≤ 200 :=
    coarse_bound (by linarith only [hl]) (by linarith only [hu])
  have htangent : 30 * Real.sqrt e ≤ e + 225 := by
    nlinarith only [sq_nonneg (Real.sqrt e - 15), Real.sq_sqrt he]
  linarith only [hg, ht, hd, hc, htangent, hb]

/-- Uniform floor for all descendants with the same rank-Q approximation.
A loss of 1/10000 in the mass at a late depth is allowed. -/
def floorValue (g : ℝ) : ℝ := max 0 ((10000*g - 162) / 10001)

theorem floor_le {g b e v : ℝ} (h : Comparison g b e)
    (hv : 0 ≤ v) (hb : b ≤ v + 1/10000) : floorValue g ≤ v := by
  unfold floorValue
  refine max_le hv ?_
  linarith only [comparison_linear h, hb]

theorem mean_bound {n : ℕ} (g : Fin n → ℝ)
    (hg : (91/1000 : ℝ) * n ≤ ∑ i, g i) :
    (7/100 : ℝ) * n ≤ ∑ i, floorValue (g i) := by
  have ht : (∑ i, 10000 * g i) ≤ ∑ i, (10001 * floorValue (g i) + 162) := by
    refine sum_le_sum fun i _ => ?_
    have h : (10000 * g i - 162) / 10001 ≤ floorValue (g i) := le_max_right _ _
    linarith only [h]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ht
  linarith only [ht, hg, Nat.cast_nonneg (α := ℝ) n]

theorem row_lower {n w r : ℝ} (hn : 50 ≤ n) (hw : 0 ≤ w)
    (h : (3*n - 1) * w ≤ 2 * n^2 * r) : 149/100 * w ≤ n * r := by
  have hn' : 0 < 2 * n := by linarith only [hn]
  apply le_of_mul_le_mul_left _ hn'
  have gap := mul_le_mul_of_nonneg_right hn hw
  calc
    _ ≤ (3*n - 1) * w := by linarith only [gap]
    _ ≤ 2 * n^2 * r := h
    _ = _ := by ring

theorem lower_sum {n : ℕ} {w : ℝ} (r g : Fin n → ℝ)
    (hn : 50 ≤ (n:ℝ)) (hw : 0 ≤ w)
    (hr : ∀ i, (3 * (n : ℝ) - 1) * w ≤ 2 * (n : ℝ)^2 * r i)
    (hg : (91/1000 : ℝ) * n ≤ ∑ i, g i) :
    99/1000 * w ≤ ∑ i, r i * floorValue (g i) := by
  have hn' : 0 < (n : ℝ) := by linarith only [hn]
  apply le_of_mul_le_mul_left _ hn'
  calc
    _ ≤ (149/100 * w) * (7/100 * (n : ℝ)) := by
      linarith only [mul_nonneg hn'.le hw]
    _ ≤ (149/100 * w) * (∑ i, floorValue (g i)) :=
      mul_le_mul_of_nonneg_left (mean_bound g hg) (by positivity)
    _ ≤ (n : ℝ) * ∑ i, r i * floorValue (g i) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro i _
      rw [← mul_assoc (n : ℝ)]
      exact mul_le_mul_of_nonneg_right (row_lower hn hw (hr i)) (le_max_left _ _)

end
end CollatzDeltaOne.Reserve
