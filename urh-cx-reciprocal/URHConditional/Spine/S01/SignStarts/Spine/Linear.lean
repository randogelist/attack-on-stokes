import URHConditional.Spine.S01.SignStarts.Spine.Tables
import URHConditional.Spine.S01.SignStarts.Spine.SpacedBudget

/-! A direct comparison for linear coefficient growth at six and seven runs.
The three ranges use orders zero, seven and nine.  The last range is
estimated by a telescoping inequality valid at every finite cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
noncomputable section
namespace URHConditional.S01Core.SignStarts
namespace LinearAux

def plan : Plan where
  order := fun r => if r ≤ 6 then 0 else if r ≤ 14 then 7 else 9
  poleK := 7
  split := 5/2
  order_le := fun r => by
    split
    · decide
    split <;> decide
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

theorem small_sum :
    (∑ r ∈ Finset.Icc (2 : ℕ) 6, Real.sqrt (r : ℝ)) ≤ 10 := by
  have h2 : Real.sqrt 2 ≤ 143/100 := by rw [Real.sqrt_le_iff]; norm_num
  have h3 : Real.sqrt 3 ≤ 7/4 := by rw [Real.sqrt_le_iff]; norm_num
  have h4 : Real.sqrt 4 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have h5 : Real.sqrt 5 ≤ 9/4 := by rw [Real.sqrt_le_iff]; norm_num
  have h6 : Real.sqrt 6 ≤ 5/2 := by rw [Real.sqrt_le_iff]; norm_num
  rw [show Finset.Icc (2 : ℕ) 6 = {2,3,4,5,6} by decide]
  norm_num [Finset.sum_insert] at *
  linarith

theorem middle_sum :
    (∑ r ∈ Finset.Icc (7 : ℕ) 14, 1 / (r : ℝ)^3) ≤ 19/2000 := by
  rw [show Finset.Icc (7 : ℕ) 14 = {7,8,9,10,11,12,13,14} by decide]
  norm_num [Finset.sum_insert]

theorem first_bill (h : ℕ) :
    bill linear 14 (initial h) plan ≤ 10 + initial h 7 * (19/2000) := by
  have he : Finset.Icc (2 : ℕ) 14 = Finset.Icc 2 6 ∪ Finset.Icc 7 14 := by decide
  have hd : Disjoint (Finset.Icc (2 : ℕ) 6) (Finset.Icc 7 14) := by
    refine Finset.disjoint_left.mpr fun r hr hs => ?_
    have h₁ := (Finset.mem_Icc.mp hr).2
    have h₂ := (Finset.mem_Icc.mp hs).1
    omega
  unfold bill
  rw [he, Finset.sum_union hd]
  refine add_le_add (le_trans ?_ small_sum) (le_trans ?_
    (mul_le_mul_of_nonneg_left middle_sum
      (show 0 ≤ initial h 7 from cost_nonneg 7 (Finset.range h) (by decide))))
  · refine le_of_eq (Finset.sum_congr rfl fun r hr => ?_)
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
    have hp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have ho : plan.order r = 0 := by simp [plan, hu]
    unfold linear charge
    rw [ho, show initial h 0 = 1 from cost_zero _, zero_add, pow_one,
      ← mul_div_assoc, mul_one, div_eq_iff (Real.sqrt_pos.mpr hp).ne',
      ← pow_two, Real.sq_sqrt hp.le]
  · rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun r hr => ?_)
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
    have hp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have ho : plan.order r = 7 := by simp [plan, show ¬ r ≤ 6 by omega, hu]
    unfold linear charge
    rw [ho, show 7+1 = 2*4 by decide, pow_mul, Real.sq_sqrt hp.le]
    field_simp <;> ring

theorem last_term (h r : ℕ) (hr : 15 ≤ r) :
    linear r * charge (initial h) plan r = initial h 9 * (1 / (r : ℝ)^4) := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ho : plan.order r = 9 := by
    simp [plan, show ¬ r ≤ 6 by omega, show ¬ r ≤ 14 by omega]
  unfold linear charge
  rw [ho, show 9+1 = 2*5 by decide, pow_mul, Real.sq_sqrt hp.le]
  field_simp <;> ring

theorem tail_step (t : ℝ) (ht : 0 < t) :
    1/(t+1)^4 + 1/(3*(t+1)^3) ≤ 1/(3*t^3) := by
  have he : 1/(3*t^3) - (1/(t+1)^4 + 1/(3*(t+1)^3)) =
      (6*t^2 + 4*t + 1) / (3*t^3*(t+1)^4) := by
    field_simp <;> ring
  rw [← sub_nonneg, he]
  positivity

theorem bill_bound (N h : ℕ) :
    bill linear N (initial h) plan ≤
      10 + initial h 7 * (19/2000) + initial h 9 * (1/(3*14^3)) := by
  have hc : 0 ≤ initial h 9 := cost_nonneg 9 (Finset.range h) (by decide)
  have aux (n : ℕ) (hn : 14 ≤ n) :
      bill linear n (initial h) plan + initial h 9 * (1/(3*(n : ℝ)^3)) ≤
        10 + initial h 7 * (19/2000) + initial h 9 * (1/(3*14^3)) := by
    induction n, hn using Nat.le_induction with
    | base =>
        push_cast
        exact add_le_add (first_bill h) le_rfl
    | succ n hn ih =>
        have he : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hs := mul_le_mul_of_nonneg_left (tail_step n hp) hc
        rw [mul_add] at hs
        unfold bill at ih ⊢
        rw [he, Finset.sum_insert (by simp : n+1 ∉ Finset.Icc 2 n),
          last_term h (n+1) (by omega)]
        push_cast
        linarith only [ih, hs]
  by_cases hn : 14 ≤ N
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg hc (show 0 ≤ 1/(3*(N : ℝ)^3) by positivity))) (aux N hn)
  · have hsub : Finset.Icc 2 N ⊆ Finset.Icc 2 14 := by
      intro r hr
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hr
      exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
    have hm : bill linear N (initial h) plan ≤ bill linear 14 (initial h) plan := by
      unfold bill
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => ?_
      have hn' : 0 ≤ charge (initial h) plan r :=
        div_nonneg (cost_nonneg (plan.order r) (Finset.range h) (plan.order_le r)) (by positivity)
      exact mul_nonneg (Nat.cast_nonneg r) hn'
    exact (hm.trans (first_bill h)).trans
      (le_add_of_nonneg_right (mul_nonneg hc (by positivity)))

theorem six_seven : initial 6 7 = 429 := by
  unfold initial cost
  rw [show Finset.range 6 = {0,1,2,3,4,5} by decide]
  norm_num [Finset.prod_insert, factor]

theorem six_nine : initial 6 9 = 5005 := by
  unfold initial cost
  rw [show Finset.range 6 = {0,1,2,3,4,5} by decide]
  norm_num [Finset.prod_insert, factor]

theorem seven_seven : initial 7 7 = 6435/8 := by
  change cost 7 (Finset.range (6+1)) = _
  rw [cost_range_succ, show cost 7 (Finset.range 6) = 429 from six_seven]
  norm_num [factor]

theorem seven_nine : initial 7 9 = 11440 := by
  change cost 9 (Finset.range (6+1)) = _
  rw [cost_range_succ, show cost 9 (Finset.range 6) = 5005 from six_nine]
  norm_num [factor]

theorem compare6 (N : ℕ) : Comparison linear N 6 plan 15 4 := by
  refine ⟨(bill_bound N 6).trans ?_, ?_⟩
  · rw [six_seven, six_nine]
    norm_num
  · norm_num [penalty, plan, six_seven]

theorem compare7 (N : ℕ) : Comparison linear N 7 plan (39/2) (9/2) := by
  refine ⟨(bill_bound N 7).trans ?_, ?_⟩
  · rw [seven_seven, seven_nine]
    norm_num
  · norm_num [penalty, plan, seven_seven]

end LinearAux

theorem uniform_six {N : ℕ} (e : EulerData) (he : e.Bounded)
    (hb : 32 * e.bound ≤ e.bias) (hp : e.pole ≤ e.bound) : Uniform e N 6 := by
  refine uniform_of_comparison (LinearAux.compare6 N) _ e.bound (by positivity) he.2 ?_
  have hb' : (32 : ℝ) * e.bound ≤ e.bias := by exact_mod_cast hb
  have hp' : (e.pole : ℝ) ≤ e.bound := by exact_mod_cast hp
  linarith only [hb', hp', show (0 : ℝ) ≤ e.bound by positivity]

theorem uniform_seven {N : ℕ} (e : EulerData) (he : e.Bounded)
    (hb : 32 * (e.bound + e.pole) ≤ e.bias) : Uniform e N 7 := by
  refine uniform_of_comparison (LinearAux.compare7 N) _ e.bound (by positivity) he.2 ?_
  have hb' : (32 : ℝ) * ((e.bound : ℝ) + e.pole) ≤ e.bias := by exact_mod_cast hb
  have hp' : (0 : ℝ) ≤ e.pole := by positivity
  linarith only [hb', hp', show (0 : ℝ) ≤ e.bound by positivity]

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.uniform_six
#print axioms URHConditional.S01Core.SignStarts.uniform_seven
