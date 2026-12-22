import URHConditional.Spine.S01.SignStarts.Spine.SpacedBudget

/-!
A certificate from the fifth moment alone. The three smallest indices use
order zero. From index five onwards the fifth moment gives a square tail.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace URHConditional.S01Core.SignStarts

namespace Fifth

def plan : Plan where
  order := fun r => if r ≤ 4 then 0 else 5
  poleK := 5
  split := 11/5
  order_le := fun r => by by_cases hr : r ≤ 4 <;> simp [hr]
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

def factors (k : ℕ) : ℝ := if k = 0 then 1 else 49

private def cap (r : ℕ) : ℝ :=
  if r ≤ 4 then (if r = 2 then 10/7 else if r = 3 then 7/4 else 2)
  else 49 * (1 / (r : ℝ)^2)

private theorem cap_nonneg (r : ℕ) : 0 ≤ cap r := by
  unfold cap
  split_ifs <;> positivity

private theorem unit_charge (r : ℕ) (hr : 2 ≤ r) :
    (r : ℝ) * charge factors plan r ≤ cap r := by
  have hrp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  by_cases hs : r ≤ 4
  · have he : charge factors plan r = 1 / Real.sqrt r := by
      simp [charge, plan, factors, hs]
    have hroot : (r : ℝ) * (1 / Real.sqrt r) = Real.sqrt r := by
      have hp := Real.sqrt_pos.2 hrp
      rw [← mul_div_assoc, mul_one, div_eq_iff hp.ne', ← pow_two, Real.sq_sqrt hrp.le]
    rw [he, hroot]
    interval_cases r <;> norm_num [cap, Real.sqrt_le_iff]
  · have he : charge factors plan r = 49 / (r : ℝ)^3 := by
      have hp : (Real.sqrt r)^(5+1) = (r : ℝ)^3 := by
        rw [show 5+1 = 2*3 by decide, pow_mul, Real.sq_sqrt hrp.le]
      simp only [charge, plan, if_neg hs, factors, if_neg (show (5 : ℕ) ≠ 0 by decide), hp]
    rw [he, cap, if_neg hs]
    exact le_of_eq (by field_simp <;> ring)

private theorem cap_sum (N : ℕ) :
    (∑ r ∈ Finset.Icc 2 N, cap r) ≤ 10/7 + 7/4 + 2 + 49 * (2/9) := by
  have h (n : ℕ) (hn : 4 ≤ n) :
      (∑ r ∈ Finset.Icc 2 n, cap r) + 49 * (2/(2*(n : ℝ)+1)) ≤
        10/7 + 7/4 + 2 + 49 * (2/9) := by
    induction n, hn using Nat.le_induction with
    | base =>
        have he : Finset.Icc 2 4 = ({2,3,4} : Finset ℕ) := by decide
        rw [he]
        norm_num [cap]
    | succ n hn ih =>
        have he : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        have hc : cap (n+1) = 49 * (1 / ((n+1 : ℕ) : ℝ)^2) := by
          rw [cap, if_neg (show ¬ n+1 ≤ 4 by omega)]
        rw [he, Finset.sum_insert (by simp : n+1 ∉ Finset.Icc 2 n), hc]
        push_cast
        linarith only [ih, inv_sq_step n (Nat.cast_nonneg n)]
  have hs : Finset.Icc 2 N ⊆ Finset.Icc 2 (max 4 N) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1,
      (Finset.mem_Icc.mp hx).2.trans (le_max_right _ _)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun r _ _ => cap_nonneg r)).trans ?_
  exact (le_add_of_nonneg_right
    (by positivity : 0 ≤ 49 * (2 / (2 * ((max 4 N : ℕ) : ℝ) + 1)))).trans
      (h _ (le_max_left 4 N))

private theorem bill_upper (e : EulerData) (hb : e.Bounded) (N : ℕ) :
    bill (fun r => |e.coeff r|) N factors plan ≤
      (e.bound : ℝ) * (10/7 + 7/4 + 2 + 49 * (2/9)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_sum N)
    (show (0 : ℝ) ≤ e.bound by positivity))
  unfold bill
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have h := (Finset.mem_Icc.mp hr).1
  have hc : 0 ≤ charge factors plan r := by
    unfold charge factors
    split_ifs <;> positivity
  refine (mul_le_mul_of_nonneg_right (hb.2 r h) hc).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (unit_charge r h) (by positivity)

theorem fits {e : EulerData} {N : ℕ} (hb : e.Bounded)
    (hsize : 32 * e.bound ≤ e.bias ∧ e.pole ≤ e.bound ∨
      32 * (e.bound + e.pole) ≤ e.bias) :
    Affordable e N factors plan := by
  have hp : penalty factors plan = 2 * (11/5 - 1) + 49 / (2 * (11/5)^4) := by
    norm_num [penalty, plan, factors]
  unfold Affordable
  rw [hp]
  refine le_trans (add_le_add (bill_upper e hb N) le_rfl) ?_
  have hd : 0 ≤ (e.bound : ℝ) := by positivity
  have hp' : 0 ≤ (e.pole : ℝ) := by positivity
  rcases hsize with ⟨hs, he⟩ | hs
  · have hu : (32 : ℝ) * e.bound ≤ e.bias := by exact_mod_cast hs
    have hv : (e.pole : ℝ) ≤ e.bound := by exact_mod_cast he
    linarith only [hd, hu, hv]
  · have hu : (32 : ℝ) * ((e.bound : ℝ) + e.pole) ≤ e.bias := by exact_mod_cast hs
    linarith only [hd, hp', hu]

theorem controls {m N : ℕ} {w : Fin m → ℤ}
    (h : moment w 5 ≤ 2401 * mass w) : Controls w N factors plan := by
  have hf : 0 ≤ factors 5 ∧ moment w 5 ≤ (factors 5)^2 * mass w := by
    norm_num [factors] <;> exact h
  refine ⟨hf, fun r _ => ?_⟩
  by_cases hr : r ≤ 4
  · have ho : plan.order r = 0 := by simp [plan, hr]
    rw [ho, moment_zero]
    norm_num [factors]
  · have ho : plan.order r = 5 := by simp [plan, hr]
    rw [ho]
    exact hf

end Fifth

/-- This criterion bypasses any assumption on a word's sign transitions. -/
theorem certified_fifth {m N : ℕ} {w : Fin m → ℤ} {e : EulerData}
    (h : moment w 5 ≤ 2401 * mass w) (hb : e.Bounded)
    (hsize : 32 * e.bound ≤ e.bias ∧ e.pole ≤ e.bound ∨
      32 * (e.bound + e.pole) ≤ e.bias) : Certified e N w :=
  ⟨Fifth.factors, Fifth.plan, Fifth.controls h, Fifth.fits hb hsize⟩

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.certified_fifth
