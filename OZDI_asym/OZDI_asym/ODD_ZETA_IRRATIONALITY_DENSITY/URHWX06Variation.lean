import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Undamp
import Mathlib.Tactic.Linarith

/-! Sufficient pointwise bounds on the first differences of an inverse weight. -/

set_option autoImplicit false
noncomputable section

open Filter

namespace Secondgen.Admission.OddURH.WX06

variable {k : ℕ → ℝ}

/-- The right-endpoint rectangle is bounded by the square-root increment. -/
private theorem sqrt_step (n : ℕ) :
    1 / Real.sqrt ((n : ℝ) + 1) ≤
      2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
  rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ (by positivity : 0 < Real.sqrt ((n : ℝ) + 1))]
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity),
    sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]

private theorem inverse_sqrt_sum (X : ℕ) :
    (∑ n ∈ Finset.range X, 1 / Real.sqrt ((n : ℝ) + 1)) ≤
      2 * Real.sqrt ((X : ℝ) + 1) := by
  calc
    _ ≤ ∑ n ∈ Finset.range X,
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) :=
      Finset.sum_le_sum (fun n _ => sqrt_step n)
    _ = 2 * Real.sqrt (X : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun n : ℕ => Real.sqrt (n : ℝ))]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (le_add_of_nonneg_right zero_le_one)) (by norm_num)

private theorem step_sum_bound {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hstep : ∀ n : ℕ, |k (n+1) - k n| ≤ C * ((n : ℝ) + 1) ^ ε / Real.sqrt ((n : ℝ) + 1))
    (X : ℕ) :
    (∑ n ∈ Finset.range X, |k (n+1) - k n|) ≤
      2 * C * ((X : ℝ) + 1) ^ ((1 : ℝ)/2 + ε) := by
  have hx : 0 < (X : ℝ) + 1 := by positivity
  calc
    _ ≤ ∑ n ∈ Finset.range X, (C * ((X : ℝ) + 1) ^ ε) * (1 / Real.sqrt ((n : ℝ) + 1)) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      have hle : (n : ℝ) + 1 ≤ (X : ℝ) + 1 :=
        add_le_add (Nat.cast_le.mpr (Finset.mem_range.mp hn).le) le_rfl
      rw [← mul_div_assoc, mul_one]
      exact (hstep n).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hle hε.le) hC) (Real.sqrt_nonneg _))
    _ ≤ (C * ((X : ℝ) + 1) ^ ε) * (2 * Real.sqrt ((X : ℝ) + 1)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (inverse_sqrt_sum X) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hx, Real.sqrt_eq_rpow]
      ring

/-- The same step estimate controls both the endpoint and the accumulated variation. -/
theorem variation_of_steps
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |k (n+1) - k n| ≤ C * ((n : ℝ) + 1) ^ ε / Real.sqrt ((n : ℝ) + 1)) :
    Variation k := by
  intro ε hε
  obtain ⟨C, hC, hstep⟩ := h ε hε
  refine ⟨|k 0| + 4 * C, by positivity, fun X => ?_⟩
  have hx : 1 ≤ (X : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg X)
  have h0 := mul_le_mul_of_nonneg_left
    (Real.one_le_rpow hx (show 0 ≤ (1 : ℝ)/2 + ε by positivity)) (abs_nonneg (k 0))
  have hend : |k X| ≤ |k 0| + ∑ n ∈ Finset.range X, |k (n+1) - k n| := by
    calc
      _ = |k 0 + ∑ n ∈ Finset.range X, (k (n+1) - k n)| := by
        rw [Finset.sum_range_sub k, add_comm (k 0), sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  linarith only [hend, step_sum_bound hC hε hstep X, h0]

/-- Finitely many exceptional steps can be absorbed into the constant for each ε. -/
theorem variation_of_eventual_steps
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |k (n+1) - k n| ≤ C * ((n : ℝ) + 1) ^ ε / Real.sqrt ((n : ℝ) + 1)) :
    Variation k := by
  apply variation_of_steps
  intro ε hε
  obtain ⟨C, hC, he⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let v : ℕ → ℝ := fun n => |k (n+1) - k n| * Real.sqrt ((n : ℝ) + 1)
  have hv : ∀ n, 0 ≤ v n := fun n => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  let D := ∑ m ∈ Finset.range N, v m
  have hD : 0 ≤ D := Finset.sum_nonneg (fun m _ => hv m)
  refine ⟨C + D, add_nonneg hC hD, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hsmall : v n ≤ D :=
      Finset.single_le_sum (fun m _ => hv m) (Finset.mem_range.mpr hn)
    have hx : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    apply (le_div_iff₀ (by positivity : 0 < Real.sqrt ((n : ℝ) + 1))).2
    exact hsmall.trans ((le_add_of_nonneg_left hC).trans
      (le_mul_of_one_le_right (add_nonneg hC hD) (Real.one_le_rpow hx hε.le)))
  · exact (hN n hn).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
      (Real.sqrt_nonneg _))

#print axioms variation_of_steps
#print axioms variation_of_eventual_steps

end Secondgen.Admission.OddURH.WX06

end
