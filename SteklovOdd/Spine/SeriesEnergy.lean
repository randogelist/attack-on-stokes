import Spine.HalfTransfer
import Spine.AngularTotal

/-! Cosine polynomials with an arbitrary choice of constant. The angular
energy is even, so its integral on a half-period is exactly halfCost. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def seriesPoly (v : ℕ → ℝ) (N : ℕ) (c : ℝ) : TrigPoly :=
  (Finsupp.onFinset (Finset.range (N+1))
    (fun n => if n = 0 then c else if n ≤ N then v (n-1) else 0)
    (by
      intro i hi
      apply Finset.mem_range.mpr
      by_contra hn
      exact hi (by simp only [if_neg (show i ≠ 0 by omega), if_neg (show ¬i ≤ N by omega)])), 0)

private theorem seriesPoly_sum (v : ℕ → ℝ) (N : ℕ) (c : ℝ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ i, g i 0 = 0) :
    (seriesPoly v N c).1.sum g = g 0 c + ∑ i ∈ Finset.range N, g (i+1) (v i) := by
  have hs : (seriesPoly v N c).1.support ⊆ Finset.range (N+1) := by
    intro i hi
    by_contra hn
    rw [Finset.mem_range] at hn
    apply Finsupp.mem_support_iff.mp hi
    simp [seriesPoly, show i ≠ 0 by omega, show ¬i ≤ N by omega]
  rw [Finsupp.sum_of_support_subset _ hs g (fun i _ => hg i), Finset.sum_range_succ', add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
  · simp [seriesPoly]
  · intro i hi
    have h : i < N := Finset.mem_range.mp hi
    simp [seriesPoly, h, Nat.succ_le_of_lt h]

theorem seriesPoly_eval (v : ℕ → ℝ) (N : ℕ) (c x : ℝ) :
    trigEval (seriesPoly v N c) x = c + halfSeries v N x := by
  rw [trigEval, seriesPoly_sum v N c (fun n a => a * Real.cos ((n : ℝ) * x)) (by simp)]
  simp [seriesPoly, halfSeries]

theorem seriesPoly_energy (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    dirichletEnergy (seriesPoly v N c) = 2 * halfCost v N := by
  rw [dirichletEnergy, seriesPoly_sum v N c (fun n a => (n : ℝ) * a ^ 2) (by simp)]
  simp [seriesPoly, halfCost]
  ring

theorem seriesPoly_half (v : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    (∫ x in (0 : ℝ)..Real.pi, angularEnergy (seriesPoly v N c) x) = halfCost v N := by
  let p := seriesPoly v N c
  have he (x : ℝ) : angularEnergy p (-x) = angularEnergy p x := by
    have hs (n : ℕ) : sineCoeff p n = 0 := by simp [p, sineCoeff, seriesPoly]
    simp only [angularEnergy, angularEntry, hs, mul_zero, zero_mul, sub_self, add_zero,
      mul_neg, Real.cos_neg]
  have hr (x : ℝ) : angularEnergy p (2 * Real.pi - x) = angularEnergy p x := by
    rw [sub_eq_neg_add, angularEnergy_periodic p (-x), he]
  have h : (∫ x in (0 : ℝ)..Real.pi, angularEnergy p x) =
      ∫ x in Real.pi..2 * Real.pi, angularEnergy p x := by
    calc
      _ = ∫ x in (0 : ℝ)..Real.pi, angularEnergy p (2 * Real.pi - x) := by simp only [hr]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left, sub_zero,
          show 2 * Real.pi - Real.pi = Real.pi by ring]
  have hc := continuous_angularEnergy p
  have ht := angularEnergy_total p
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ Real.pi) (hc.intervalIntegrable _ _), ← h,
    show dirichletEnergy p = 2 * halfCost v N from seriesPoly_energy v N c] at ht
  change (∫ x in (0 : ℝ)..Real.pi, angularEnergy p x) = halfCost v N
  linarith only [ht]

end SteklovOdd
