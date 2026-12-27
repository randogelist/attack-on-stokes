import LihWang.WX02.Spine.Boundary
import LihWang.WX02.Spine.Odds
import LihWang.WX02.Spine.Tilt
import Mathlib.Tactic.FieldSimp

/-! The extraction input is an algebraic identity for successive
permanents. This module derives the logarithmic gain at each stage. -/

noncomputable section
namespace LihWang.WX02
open Finset
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}

theorem uniform_formula (r : ℕ) :
    d r = (r.factorial : ℝ) * (1 / (r : ℝ))^r := by
  unfold d Matrix.permanent J
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, nsmul_eq_mul, Fintype.card_perm]

theorem uniform_step (r : ℕ) (hr : 0 < r) :
    d (r+1) = d r * (1 - 1 / ((r+1 : ℕ) : ℝ))^r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [uniform_formula, uniform_formula, Nat.factorial_succ, pow_succ]
  push_cast
  rw [mul_assoc (r.factorial : ℝ), ← mul_pow,
    show 1 / (r : ℝ) * (1 - 1 / ((r : ℝ) + 1)) = 1 / ((r : ℝ) + 1) by
      field_simp <;> ring]
  field_simp <;> ring

def rawStage (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (r : ℕ) : ℝ :=
  (extracted A y r).permanent / (r.factorial : ℝ) / tiltProduct y r

theorem tiltProduct_pos (hy : ∀ i, 0 < y i) (r : ℕ) : 0 < tiltProduct y r := by
  unfold tiltProduct
  refine Finset.prod_pos ?_
  intro i _
  split_ifs
  · exact hy i
  · exact zero_lt_one

theorem rawStage_pos (hp : Positive A) (hy : ∀ i, 0 < y i) (r : ℕ) :
    0 < rawStage A y r := by
  refine div_pos (div_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos r))) (tiltProduct_pos hy r)
  unfold Matrix.permanent
  refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
  refine Finset.prod_pos ?_
  intro j hj
  rw [extracted]
  split_ifs with h
  · have hpos : 0 < (if j.val < r then A (σ j) j * y j else 0) := by
      rw [if_pos h]
      exact mul_pos (hp _ _) (hy _)
    refine hpos.trans_le (Finset.single_le_sum
      (f := fun k : Fin n => if k.val < r then A (σ j) k * y k else 0) ?_ hj)
    intro k _
    split_ifs
    · exact (mul_pos (hp _ _) (hy _)).le
    · exact le_rfl
  · exact hp _ _

theorem level_raw (hn : 1 ≤ n) (hp : Positive A) (hy : ∀ i, 0 < y i)
    {r : ℕ} (hr : 0 < r) :
    level A y r = Real.log (rawStage A y r) + Real.log (d r) - Real.log (d n) := by
  have hrp := rawStage_pos hp hy r
  have hd := d_pos r hr
  have he := d_pos n hn
  rw [level, if_neg hr.ne', ← Real.log_mul hrp.ne' hd.ne',
    ← Real.log_div (mul_pos hrp hd).ne' he.ne']
  apply congrArg Real.log
  have ht := tiltProduct_pos hy r
  unfold rawStage
  field_simp <;> ring

theorem rawStage_one (A : Matrix (Fin n) (Fin n) ℝ) (hy : ∀ i, 0 < y i) :
    rawStage A y 1 = A.permanent := by
  have hx (i j : Fin n) : extracted A y 1 i j =
      A i j * (if j.val < 1 then y j else 1) := by
    unfold extracted
    by_cases hj : j.val < 1
    · rw [if_pos hj, if_pos hj, Finset.sum_eq_single_of_mem j (mem_univ j)]
      · rw [if_pos hj]
      · intro k _ hne
        have h : ¬ k.val < 1 := fun hk => hne (Fin.ext (by omega))
        rw [if_neg h]
    · rw [if_neg hj, if_neg hj, mul_one]
  have h : (extracted A y 1).permanent = A.permanent * tiltProduct y 1 := by
    unfold Matrix.permanent tiltProduct
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro σ _
    simp only [hx, Finset.prod_mul_distrib]
  rw [rawStage, h, Nat.factorial_one, Nat.cast_one, div_one,
    mul_div_cancel_right₀ _ (tiltProduct_pos hy 1).ne']

theorem stepGain_one (A : Matrix (Fin n) (Fin n) ℝ) (hy : ∀ i, 0 < y i) :
    stepGain A y 1 = 0 := by
  have h1 : d 1 = 1 := by norm_num [uniform_formula]
  have he : level A y 1 = Real.log (profile A 1) := by
    rw [level, if_neg (by decide : (1 : ℕ) ≠ 0), h1, mul_one, profile_one,
      ← rawStage_one A hy]
    apply congrArg Real.log
    unfold rawStage
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change level A y 0 - level A y 1 = 0
  rw [he, level_zero, sub_self]

def oneSuccess (r : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∏ i ∈ range r, (1-x i)) * ∑ i ∈ range r, x i / (1-x i)

/-- Algebraic witnesses only. The first r column labels are the free ones.
No logarithmic lower bound occurs in this structure. -/
structure Extraction (A : Matrix (Fin n) (Fin n) ℝ) where
  tilt : Fin n → ℝ
  pos : ∀ i, 0 < tilt i
  roots : ℕ → ℕ → ℝ
  interior : ∀ r, 2 ≤ r → r ≤ n → ∀ i ∈ range r, 0 < roots r i ∧ roots r i < 1
  unitMass : ∀ r, 2 ≤ r → r ≤ n → ∑ i ∈ range r, roots r i = 1
  coefficient : ∀ r, 2 ≤ r → r ≤ n →
    rawStage A tilt (r-1) = oneSuccess r (roots r) * rawStage A tilt r

namespace Extraction
variable (E : Extraction A)

def weight (r : ℕ) : ℝ :=
  if 2 ≤ r then ∑ i ∈ range r, (E.roots r i - 1/(r : ℝ))^2 else 0

theorem weight_nonneg (r : ℕ) : 0 ≤ E.weight r := by
  unfold weight
  split_ifs
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

theorem step_eq (hp : Positive A) (m : ℕ) (hm : 0 < m) (hmn : m+1 ≤ n) :
    stepGain A E.tilt (m+1) =
      Real.log (oneSuccess (m+1) (E.roots (m+1))) -
        (((m+1 : ℕ) : ℝ) - 1) * Real.log (1-1/((m+1 : ℕ) : ℝ)) := by
  have hn : 1 ≤ n := by omega
  have h := E.coefficient (m+1) (by omega) hmn
  have hraw := rawStage_pos hp E.pos (m+1)
  have he : 0 < oneSuccess (m+1) (E.roots (m+1)) := by
    refine pos_of_mul_pos_left ?_ hraw.le
    rw [← h]
    exact rawStage_pos hp E.pos _
  have hr : 1 < ((m+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < m+1 by omega)
  have hc : 0 < 1-1/((m+1 : ℕ) : ℝ) := sub_pos.mpr
    ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  change level A E.tilt m - level A E.tilt (m+1) = _
  rw [level_raw hn hp E.pos hm, level_raw hn hp E.pos (Nat.succ_pos m)]
  change rawStage A E.tilt m = _ at h
  rw [h, Real.log_mul he.ne' hraw.ne', uniform_step m hm,
    Real.log_mul (d_pos m hm).ne' (pow_pos hc m).ne', Real.log_pow]
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  ring

theorem bound (hp : Positive A) (r : ℕ) (hr : r ∈ range (n+1)) :
    gainCoeff r * E.weight r ≤ stepGain A E.tilt r := by
  by_cases h : 2 ≤ r
  · have hrn : r ≤ n := Nat.le_of_lt_succ (mem_range.mp hr)
    have hx := E.interior r h hrn
    have hg := stage_gain_of_odds h (card_range r) (E.unitMass r h hrn)
      (fun i hi => (hx i hi).1) (fun i hi => (hx i hi).2)
    rw [weight, if_pos h]
    cases r with
    | zero => omega
    | succ m =>
      rw [E.step_eq hp m (by omega) hrn]
      exact hg
  rw [weight, if_neg h, mul_zero]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp [stepGain]
  · rw [stepGain_one A E.pos]

def stages (hn : 1 ≤ n) (hp : Positive A) : Stages A where
  tilt := E.tilt
  weight := E.weight
  tilt_pos := E.pos
  endpoint_pos := endpoint_pos hn hp
  nonneg := fun r _ => E.weight_nonneg r
  local_gain := E.bound hp

theorem lower (hn : 1 ≤ n) (hp : Positive A) :
    Real.exp (energy (range (n+1)) (level A E.tilt n) E.weight) ≤ profile A 1 :=
  (E.stages hn hp).lower

end Extraction
end LihWang.WX02
end
