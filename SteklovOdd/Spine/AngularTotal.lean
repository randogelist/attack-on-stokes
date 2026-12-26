import Spine.AngularDefs

/-! Full-circle normalization of the angular Dirichlet density. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem angular_difference_zero {n m : ℕ} (hne : n ≠ m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos (((n : ℝ) - m) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (((n : ℝ) - m) * x)) = 0 := by
  have hpos (i j : ℕ) (h : j < i) :
      (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos (((i : ℝ) - j) * x)) = 0 ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (((i : ℝ) - j) * x)) = 0 := by
    let w : ℝ → ℝ := fun _ => 1
    have hw (a b : ℝ) : IntervalIntegrable w volume a b := intervalIntegrable_const
    have hp : Function.Periodic w (2 * Real.pi / ((i - j + 1 : ℕ) : ℝ)) := fun _ => rfl
    simpa only [w, one_mul, Nat.cast_sub h.le] using
      weighted_trig_zero (Nat.succ_pos (i - j)) hw hp (Nat.sub_pos_of_lt h) (Nat.lt_succ_self _)
  rcases lt_or_gt_of_ne hne with h | h
  · have he : (n : ℝ) - m = -((m : ℝ) - n) := (neg_sub _ _).symm
    obtain ⟨hc, hs⟩ := hpos m n h
    constructor
    · simp only [he, neg_mul, Real.cos_neg, hc]
    · simp only [he, neg_mul, Real.sin_neg, intervalIntegral.integral_neg, hs, neg_zero]
  · exact hpos n m h

private theorem angularEntry_offdiag (p : TrigPoly) {n m : ℕ} (hne : n ≠ m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, angularEntry p n m x) = 0 := by
  obtain ⟨hc, hs⟩ := angular_difference_zero hne
  have hC (a : ℝ) : Continuous (fun x : ℝ => a * Real.cos (((n : ℝ) - m) * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hS (a : ℝ) : Continuous (fun x : ℝ => a * Real.sin (((n : ℝ) - m) * x)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  simp only [angularEntry]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hC _).intervalIntegrable _ _) ((hS _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, hc, hs, mul_zero, add_zero]

private theorem angularEntry_diag (p : TrigPoly) (n : ℕ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, angularEntry p n n x) =
      Real.pi * ((n : ℝ) * (p.1 n) ^ 2 + (n : ℝ) * (sineCoeff p n) ^ 2) := by
  have h : angularWeight n n = (n : ℝ) / 2 := by
    unfold angularWeight
    by_cases hn : n = 0
    · simp [hn]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact (div_eq_iff (add_pos hn' hn').ne').mpr (by ring)
  simp only [angularEntry, h, sub_self, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private theorem angular_sine_sum (p : TrigPoly) :
    (∑ n ∈ angularSupport p, (n : ℝ) * (sineCoeff p n) ^ 2) =
      p.2.sum (fun n b => ((n + 1 : ℕ) : ℝ) * b ^ 2) := by
  calc
    _ = ∑ n ∈ p.2.support.image Nat.succ, (n : ℝ) * (sineCoeff p n) ^ 2 := by
      symm
      refine Finset.sum_subset (show p.2.support.image Nat.succ ⊆ angularSupport p from
        Finset.subset_union_right) ?_
      intro n _ hn
      cases n with
      | zero => simp
      | succ j =>
        have hj : j ∉ p.2.support := fun h => hn (Finset.mem_image_of_mem Nat.succ h)
        simp [sineCoeff, Finsupp.notMem_support_iff.mp hj]
    _ = _ := by
      rw [Finset.sum_image (g := Nat.succ) (fun _ _ _ _ h => Nat.succ.inj h)]
      simp [Finsupp.sum, sineCoeff]

/-- Every mixed frequency integrates to zero. At each positive frequency
the radial weight is n/2, giving exactly the native Dirichlet normalization. -/
theorem angularEnergy_total (p : TrigPoly) :
    (∫ x in (0 : ℝ)..2 * Real.pi, angularEnergy p x) = dirichletEnergy p := by
  have hrow (n : ℕ) : Continuous (fun x => ∑ m ∈ angularSupport p, angularEntry p n m x) :=
    continuous_finsetSum _ (fun m _ => continuous_angularEntry p n m)
  have hc : (∑ n ∈ angularSupport p, (n : ℝ) * (p.1 n) ^ 2) =
      p.1.sum (fun n a => (n : ℝ) * a ^ 2) :=
    (Finsupp.sum_of_support_subset p.1
      (show p.1.support ⊆ angularSupport p from Finset.subset_union_left)
      (fun n a => (n : ℝ) * a ^ 2) (by simp)).symm
  unfold angularEnergy
  rw [intervalIntegral.integral_finsetSum (s := angularSupport p)
    (f := fun n x => ∑ m ∈ angularSupport p, angularEntry p n m x)
    (fun n _ => (hrow n).intervalIntegrable _ _), dirichletEnergy,
    ← hc, ← angular_sine_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [intervalIntegral.integral_finsetSum (s := angularSupport p)
    (f := angularEntry p n) (fun m _ => (continuous_angularEntry p n m).intervalIntegrable _ _),
    Finset.sum_eq_single_of_mem n hn]
  · exact angularEntry_diag p n
  · exact fun m _ hmn => angularEntry_offdiag p hmn.symm

end SteklovOdd
