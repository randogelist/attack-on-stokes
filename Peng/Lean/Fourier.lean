import FourierCharge
import FourierPositive

/-! The two-variable certificate reduces the Peng estimate to the scalar
inequality for every ratio and every positive amplitude parameter. -/
noncomputable section
namespace Peng.Fourier
open Finset OMA.S_arxiv_2606_27606

variable {rows : Rows} {h : ℝ → ℝ}

theorem spent_sum (h : ℝ → ℝ)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, spent h x a b) = 2 * A N x * E3 N x := by
  have vc : ∀ i, N < i → v x i = 0 := by
    intro i hi
    simp [v, cut i hi]
  rw [A,mul_sum, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have hap := (mem_Icc.mp ha).1
  let g (b : ℕ) := 2-h (ratio a (a+b))
  calc
    _ = x a * ((∑ b ∈ Icc 1 N, outgoing h a b * (v x b)^2) +
              ∑ b ∈ Icc 1 N, g b * (v x (a+b))^2) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold spent g
      rw [q_sq hx,q_sq hx,ratio_add hap]
      ring
    _ = 2 * x a * E3 N x := by
      rw [shiftSum N a g _ vc, ← sum_add_distrib, mul_sum, ← energy, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold outgoing
      split
      · rename_i hlt
        dsimp only [g]
        rw [Nat.add_sub_of_le hlt.le]
        ring
      · ring

theorem gap_sum (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (hd : Diagonal rows h) (ht : ∀ r z : ℝ, 1 < r → 0 < z → Test rows h r z)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    2*(406/1000)*(∑ a ∈ Icc 1 N, (y x a)^3) ≤
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, gap rows h x a b := by
  have cmp : 2 * (2*(406/1000)*(∑ a ∈ Icc 1 N, (y x a)^3)) ≤
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (gap rows h x a b + gap rows h x b a) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun a ha => ?_
    have hp := (mem_Icc.mp ha).1
    calc
      _ = ∑ b ∈ Icc 1 N, if a = b then 2*(2*(406/1000)*(y x a)^3) else 0 := by
        simp [ha]
      _ ≤ _ := by
        refine sum_le_sum fun b hb => ?_
        have hbp := (mem_Icc.mp hb).1
        split
        · rename_i hab
          subst b
          linarith only [gap_diag hh hd hx hp]
        · rename_i hab
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact gap_offdiag hh ht hx hp hlt
          · rw [add_comm]; exact gap_offdiag hh ht hx hbp hgt
  simp only [sum_add_distrib] at cmp
  rw [sum_comm (f := fun a b => gap rows h x b a)] at cmp
  linarith only [cmp]

/-- The diagonal reserve and the Fourier quadratic form are both retained. -/
theorem bound_remainder
    (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (hd : demandSq 1 ≤ 8*(2-h 2)*(1-F rows 0 0-406/1000))
    (ht : ∀ r z : ℝ, 1 < r → 0 < z → Test rows h r z)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (200069 / 100000) * (A N x * E3 N x - P rows N x -
      406/1000 * (∑ a ∈ Icc 1 N, (y x a)^3)) := by
  have cmp := gap_sum hh hd ht N x hx
  simp only [gap,sum_sub_distrib,← mul_sum,div_eq_mul_inv,← sum_mul] at cmp
  rw [spent_sum h N x hx cut] at cmp
  change _ ≤ 2 * A N x * E3 N x - 2*P rows N x - C N x * scale⁻¹ at cmp
  unfold scale at cmp
  linarith only [cmp]

/-- The analytic conclusion for the two-variable Fourier certificate. -/
theorem bound (hw : ∀ w ∈ rows, 0 ≤ w.1)
    (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (hd : demandSq 1 ≤ 8*(2-h 2)*(1-F rows 0 0-406/1000))
    (ht : ∀ r z : ℝ, 1 < r → 0 < z → Test rows h r z)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (200069 / 100000) * A N x * E3 N x := by
  have hy : 0 ≤ ∑ a ∈ Icc 1 N, (y x a)^3 :=
    sum_nonneg fun a _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx a)) _
  linarith only [hy,P_nonneg hw N x,bound_remainder hh hd ht N x hx cut]

/-- An explicit criterion for the exact factor, conditional on the same
two-variable scalar test. -/
theorem exact_of_remainder
    (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (hd : demandSq 1 ≤ 8*(2-h 2)*(1-F rows 0 0-406/1000))
    (ht : ∀ r z : ℝ, 1 < r → 0 < z → Test rows h r z)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (res : 69/200069 * (A N x * E3 N x) ≤ P rows N x +
      406/1000 * (∑ a ∈ Icc 1 N, (y x a)^3)) :
    C N x ≤ 2 * A N x * E3 N x := by
  linarith only [res,bound_remainder hh hd ht N x hx cut]

end Peng.Fourier
