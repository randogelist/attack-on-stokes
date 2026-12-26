import Spine.WeightedProducts
import Spine.FourierCancel
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Full-circle cosine orthogonality and the mass of a finite profile. -/

namespace SteklovOdd

open MeasureTheory

private theorem full_cosine_pair_le {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos ((i : ℝ) * x) * Real.cos ((j : ℝ) * x)) =
      if i = j then Real.pi else 0 := by
  let w : ℝ → ℝ := fun _ => 1
  have hw (a b : ℝ) : IntervalIntegrable w volume a b := intervalIntegrable_const
  have hm := Nat.succ_pos (i + j)
  have hp : Function.Periodic w (2 * Real.pi / ((i + j + 1 : ℕ) : ℝ)) := fun _ => rfl
  have hplus := weighted_trig_zero hm hw hp (show 0 < i + j by omega) (Nat.lt_succ_self _)
  by_cases he : i = j
  · have hminus :
        (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.cos (((j - i : ℕ) : ℝ) * x)) = 2 * Real.pi ∧
        (∫ x in (0 : ℝ)..2 * Real.pi, w x * Real.sin (((j - i : ℕ) : ℝ) * x)) = 0 := by
      simp [he, w, intervalIntegral.integral_const, smul_eq_mul]
    have hc := (weighted_trig_block hij hw hplus hminus).1
    simp only [w, one_mul] at hc
    rw [hc, if_pos he]
    ring
  · have hminus := weighted_trig_zero hm hw hp (show 0 < j - i by omega) (by omega)
    simpa only [w, one_mul, if_neg he, zero_div] using
      (weighted_trig_block hij hw hplus hminus).1

theorem full_cosine_pair {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos ((i : ℝ) * x) * Real.cos ((j : ℝ) * x)) =
      if i = j then Real.pi else 0 := by
  rcases le_or_gt i j with hij | hji
  · exact full_cosine_pair_le hi hij
  · have he (x : ℝ) : Real.cos ((j : ℝ) * x) * Real.cos ((i : ℝ) * x) =
        Real.cos ((i : ℝ) * x) * Real.cos ((j : ℝ) * x) := mul_comm _ _
    simpa only [he, if_neg hji.ne, if_neg hji.ne'] using full_cosine_pair_le hj hji.le

/-- Injectivity removes every off-diagonal term. The use of angular measure
gives π times the unweighted sum of squares. -/
theorem full_cosine_sum (a : ℕ →₀ ℝ) (f : ℕ → ℕ) (hf : Function.Injective f)
    (hp : ∀ i, 0 < f i) :
    (∫ x in (0 : ℝ)..2 * Real.pi,
      (∑ l ∈ a.support, a l * Real.cos ((f l : ℝ) * x)) ^ 2) =
      Real.pi * ∑ l ∈ a.support, (a l) ^ 2 := by
  let C (i : ℕ) (x : ℝ) := a i * Real.cos ((f i : ℝ) * x)
  let F (x : ℝ) := ∑ i ∈ a.support, C i x
  have hc (i : ℕ) : Continuous (C i) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hs : Continuous F := by
    unfold F
    refine continuous_finsetSum a.support ?_
    exact fun i _ => hc i
  have hpair (i j : ℕ) :
      (∫ x in (0 : ℝ)..2 * Real.pi, C i x * C j x) =
        (a i * a j) * (if f i = f j then Real.pi else 0) := by
    have he (x : ℝ) : C i x * C j x =
        (a i * a j) * (Real.cos ((f i : ℝ) * x) * Real.cos ((f j : ℝ) * x)) := by
      unfold C
      ring
    simp only [he]
    rw [intervalIntegral.integral_const_mul, full_cosine_pair (hp i) (hp j)]
  have he (x : ℝ) : F x ^ 2 = ∑ i ∈ a.support, C i x * F x := by
    rw [pow_two]
    exact Finset.sum_mul a.support (fun i => C i x) (F x)
  change (∫ x in (0 : ℝ)..2 * Real.pi, F x ^ 2) = _
  simp only [he]
  rw [intervalIntegral.integral_finsetSum (s := a.support) (f := fun i x => C i x * F x)
    (fun i _ => ((hc i).mul hs).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [F, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s := a.support) (f := fun j x => C i x * C j x)
    (fun j _ => ((hc i).mul (hc j)).intervalIntegrable _ _), Finset.sum_eq_single_of_mem i hi]
  · rw [hpair, if_pos rfl]
    ring
  · intro j _ hji
    have hne : f i ≠ f j := fun h => hji (hf h).symm
    rw [hpair, if_neg hne, mul_zero]

end SteklovOdd
