import OddZeta.Uniform10r3.Spine.RadialBound

/-! Passing from the Vandermonde determinant to the ordered pair sum. -/
noncomputable section
namespace UniformOddZeta.Fourier

theorem vandermonde_log {k : ℕ} (z : Fin k → ℂ) (h : Function.Injective z) :
    2 * Real.log ‖(Matrix.vandermonde z).det‖ = logPairs Finset.univ z := by
  let F : Fin k → Fin k → ℝ := fun i j =>
    if i < j then Real.log ‖z j - z i‖ else 0
  have hd : (Matrix.vandermonde z).det =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j => i < j), (z j - z i) := by
    refine (Matrix.det_vandermonde z).trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j <;> simp
  have hn (i : Fin k) : ∀ j ∈ Finset.univ.filter (fun j => i < j), ‖z j - z i‖ ≠ 0 := by
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h.ne hij.ne'))
  have ht : Real.log ‖(Matrix.vandermonde z).det‖ = ∑ i, ∑ j, F i j := by
    have hp : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (∏ j ∈ Finset.univ.filter (fun j => i < j), ‖z j - z i‖) ≠ 0 :=
      fun i _ => Finset.prod_ne_zero_iff.mpr (hn i)
    rw [hd]
    simp only [norm_prod]
    rw [Real.log_prod hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_prod (hn i), Finset.sum_filter]
  calc
    _ = (∑ i, ∑ j, F i j) + (∑ i, ∑ j, F j i) := by
      rw [ht, two_mul]
      exact congrArg (fun x : ℝ => (∑ i, ∑ j, F i j) + x)
        (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := F))
    _ = logPairs Finset.univ z := by
      rw [← Finset.sum_add_distrib, logPairs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib,
        ← Finset.add_sum_erase Finset.univ (fun j => F i j + F j i) (Finset.mem_univ i),
        show F i i + F i i = 0 by simp [F], zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hji | hij
      · simp only [F, if_pos hji, if_neg (not_lt.mpr hji.le), zero_add]
      · simp only [F, if_pos hij, if_neg (not_lt.mpr hij.le), add_zero]
        exact congrArg Real.log (norm_sub_rev _ _)

end UniformOddZeta.Fourier
