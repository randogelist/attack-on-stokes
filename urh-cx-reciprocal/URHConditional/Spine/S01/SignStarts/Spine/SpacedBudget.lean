import URHConditional.Spine.S01.SignStarts.Spine.Budget
import URHConditional.Spine.S01.SignStarts.Spine.Spacing

/-!
Using order five at every coefficient cancels the square roots.
A finite telescoping estimate then controls the charge at every precision.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace URHConditional.S01Core.SignStarts

theorem inv_sq_step (t : ℝ) (ht : 0 ≤ t) :
    1/(t+1)^2 + 2/(2*(t+1)+1) ≤ 2/(2*t+1) := by
  have he : 2/(2*t+1) - (1/(t+1)^2 + 2/(2*(t+1)+1)) =
      1 / ((2*t+1)*(2*(t+1)+1)*(t+1)^2) := by
    field_simp <;> ring
  rw [← sub_nonneg, he]
  positivity

theorem inv_sq_sum (N : ℕ) :
    (∑ r ∈ Finset.Icc 2 N, 1 / (r : ℝ)^2) ≤ 2/3 := by
  have h (n : ℕ) (hn : 1 ≤ n) :
      (∑ r ∈ Finset.Icc 2 n, 1 / (r : ℝ)^2) + 2/(2*(n : ℝ)+1) ≤ 2/3 := by
    induction n, hn using Nat.le_induction with
    | base =>
        have he : Finset.Icc 2 1 = (∅ : Finset ℕ) := by
          ext x
          simp [Finset.mem_Icc] <;> omega
        norm_num [he]
    | succ n hn ih =>
        have he : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [he, Finset.sum_insert (by simp : n+1 ∉ Finset.Icc 2 n)]
        push_cast
        linarith only [ih, inv_sq_step n (Nat.cast_nonneg n)]
  by_cases hn : 1 ≤ N
  · exact le_trans (le_add_of_nonneg_right
      (show 0 ≤ 2/(2*(N : ℝ)+1) by positivity)) (h N hn)
  · have he : Finset.Icc 2 N = (∅ : Finset ℕ) := by
      ext x
      simp [Finset.mem_Icc] <;> omega
    norm_num [he]

private theorem order_five_bill (e : EulerData) (hb : e.Bounded) (C : ℝ)
    (hC : 0 ≤ C) (N : ℕ) :
    (∑ r ∈ Finset.Icc 2 N, |e.coeff r| * (C / (Real.sqrt r)^(5+1))) ≤
      (e.bound : ℝ) * C * (2/3) := by
  calc
    _ ≤ ∑ r ∈ Finset.Icc 2 N, (e.bound : ℝ) * C * (1 / (r : ℝ)^2) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' := (Finset.mem_Icc.mp hr).1
      have hrp : 0 < (r : ℝ) := by
        exact_mod_cast (show 0 < r by omega)
      have hs : (Real.sqrt r)^(5+1) = (r : ℝ)^3 := by
        rw [show 5+1 = 2*3 by decide, pow_mul, Real.sq_sqrt hrp.le]
      rw [hs]
      refine (mul_le_mul_of_nonneg_right (hb.2 r hr')
        (show 0 ≤ C / (r : ℝ)^3 by positivity)).trans_eq ?_
      field_simp <;> ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (inv_sq_sum N) (by positivity)

private theorem five_total (e : EulerData) (C : ℝ) (hc : C ≤ 25)
    (hsize : 32 * e.bound ≤ e.bias ∧ e.pole ≤ e.bound ∨
      32 * (e.bound + e.pole) ≤ e.bias) :
    (e.bound : ℝ) * C * (2/3) + (e.pole : ℝ) * (2 + C/32) ≤
      (611/1000 : ℝ) * (e.bias : ℝ) := by
  have hd : 0 ≤ (e.bound : ℝ) := by positivity
  have hp : 0 ≤ (e.pole : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hc hd
  have h2 := mul_le_mul_of_nonneg_left hc hp
  rcases hsize with ⟨hb, hp'⟩ | hb
  · have hb' : (32 : ℝ) * e.bound ≤ e.bias := by exact_mod_cast hb
    have hr : (e.pole : ℝ) ≤ e.bound := by exact_mod_cast hp'
    linarith only [h1, h2, hb', hr, hd]
  · have hb' : (32 : ℝ) * ((e.bound : ℝ) + e.pole) ≤ e.bias := by exact_mod_cast hb
    linarith only [h1, h2, hb', hp, hd]

/-- A single choice of order suffices at all indices and at the pole. -/
def fivePlan : Plan where
  order := fun _ => 5
  poleK := 5
  split := 2
  order_le := fun _ => by decide
  poleLo := by decide
  poleHi := by decide
  split_ge := by norm_num

theorem affordable_five {e : EulerData} {N : ℕ} {c : ℕ → ℝ}
    (hc : 0 ≤ c 5) (hs : c 5 ≤ 25) (hb : e.Bounded)
    (hsize : 32 * e.bound ≤ e.bias ∧ e.pole ≤ e.bound ∨
      32 * (e.bound + e.pole) ≤ e.bias) :
    Affordable e N c fivePlan := by
  have hp : penalty c fivePlan = 2 + c 5 / 32 := by
    norm_num [penalty, fivePlan] <;> ring
  unfold Affordable
  rw [hp]
  exact le_trans (add_le_add (order_five_bill e hb (c 5) hc N) le_rfl)
    (five_total e (c 5) hs hsize)

/-- Only the fifth moment is needed here. -/
theorem certified_order_five {m N : ℕ} {w : Fin m → ℤ} {e : EulerData}
    (he : moment w 5 ≤ (cost 5 (starts w))^2 * mass w)
    (hs : cost 5 (starts w) ≤ 25) (hb : e.Bounded)
    (hsize : 32 * e.bound ≤ e.bias ∧ e.pole ≤ e.bound ∨
      32 * (e.bound + e.pole) ≤ e.bias) : Certified e N w := by
  have hc := cost_nonneg 5 (starts w) (by decide)
  refine ⟨fun k => cost k (starts w), fivePlan, ?_,
    affordable_five (c := fun k => cost k (starts w)) hc hs hb hsize⟩
  exact ⟨⟨hc, he⟩, fun _ _ => ⟨hc, he⟩⟩

theorem certified_of_cost {m N : ℕ} {w : Fin m → ℤ} {e : EulerData}
    (he : MomentEstimate w) (hs : cost 5 (starts w) ≤ 12) (hb : e.Bounded)
    (hsize : 32 * e.bound ≤ e.bias ∧ e.pole ≤ e.bound ∨
      32 * (e.bound + e.pole) ≤ e.bias) : Certified e N w :=
  certified_order_five (he 5 (by decide)) (hs.trans (by norm_num)) hb hsize

theorem certified_of_spaced {m N : ℕ} {w : Fin m → ℤ} {e : EulerData}
    (he : MomentEstimate w) (hs : Spaced (starts w)) (hb : e.Bounded)
    (hsize : 32 * e.bound ≤ e.bias ∧ e.pole ≤ e.bound ∨
      32 * (e.bound + e.pole) ≤ e.bias) : Certified e N w :=
  certified_of_cost he ((spaced_cost_strong hs).trans (by norm_num)) hb hsize

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.certified_order_five
#print axioms URHConditional.S01Core.SignStarts.certified_of_spaced
