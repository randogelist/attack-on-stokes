import Spine.WXRay

/-! Rotating a finite trace stays in the min–max trial space. Rotation acts
by orthogonal matrices on the cosine/sine pair at each physical frequency. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem sun_eval_over (p : TrigPoly) {S : Finset ℕ}
    (hs : angularSupport p ⊆ S) (x : ℝ) :
    trigEval p x = ∑ n ∈ S, radialCoeff p x n := by
  rw [← polarTrace_one]
  simp only [polarTrace, one_pow, one_mul]
  refine Finset.sum_subset hs ?_
  intro n _ hn
  obtain ⟨hc, ht⟩ := wx_coeff_zero p n hn
  simp only [radialCoeff, hc, ht, zero_mul, add_zero]

private theorem sun_energy_over (p : TrigPoly) {S : Finset ℕ}
    (hs : angularSupport p ⊆ S) :
    dirichletEnergy p = Real.pi * ∑ n ∈ S, (n : ℝ) * wxMode p n := by
  rw [wx_energy]
  refine congrArg (Real.pi * ·) (Finset.sum_subset hs ?_)
  intro n _ hn
  obtain ⟨hc, ht⟩ := wx_coeff_zero p n hn
  simp [wxMode, hc, ht]

/-- Pull back a trial by the angular translation x ↦ x + β. -/
theorem sun_rotate_trial (p : TrigPoly) (β : ℝ) :
    ∃ q : TrigPoly, (∀ x, trigEval q x = trigEval p (x+β)) ∧
      dirichletEnergy q = dirichletEnergy p := by
  have hc : ∀ n, radialCoeff p β n ≠ 0 → n ∈ angularSupport p := by
    intro n hn
    by_contra h
    obtain ⟨ha, hb⟩ := wx_coeff_zero p n h
    exact hn (by simp [radialCoeff, ha, hb])
  have ht : ∀ n : ℕ, tangentialCoeff p β (n+1) ≠ 0 → n ∈ Finset.range (wxDegree p) := by
    intro n hn
    have hs : n+1 ∈ angularSupport p := by
      by_contra h
      obtain ⟨ha, hb⟩ := wx_coeff_zero p (n+1) h
      exact hn (by simp [tangentialCoeff, ha, hb])
    exact Finset.mem_range.mpr ((Nat.lt_succ_self n).trans (Finset.mem_range.mp (wxDegree_sub p hs)))
  let q : TrigPoly :=
    (Finsupp.onFinset (angularSupport p) (radialCoeff p β) hc,
      Finsupp.onFinset (Finset.range (wxDegree p)) (fun n => tangentialCoeff p β (n+1)) ht)
  have hcq (n : ℕ) : q.1 n = radialCoeff p β n := by
    simp only [q, Finsupp.onFinset_apply]
  have htq (n : ℕ) : sineCoeff q n = tangentialCoeff p β n := by
    cases n with
    | zero => simp [sineCoeff, tangentialCoeff]
    | succ j => simp [sineCoeff, q, Finsupp.onFinset_apply]
  let S := angularSupport q ∪ angularSupport p
  have hq : angularSupport q ⊆ S := Finset.subset_union_left
  have hp : angularSupport p ⊆ S := Finset.subset_union_right
  refine ⟨q, ?_, ?_⟩
  · intro x
    rw [sun_eval_over q hq, sun_eval_over p hp]
    refine Finset.sum_congr rfl ?_
    intro n _
    unfold radialCoeff
    rw [hcq, htq]
    unfold radialCoeff tangentialCoeff
    rw [mul_add (n : ℝ) x β, Real.cos_add, Real.sin_add]
    ring
  · rw [sun_energy_over q hq, sun_energy_over p hp]
    refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
    intro n _
    have he : wxMode q n = wxMode p n := by
      change q.1 n ^ 2 + sineCoeff q n ^ 2 = wxMode p n
      rw [hcq, htq, wx_rotate_sq]
    rw [he]

#print axioms sun_rotate_trial

end SteklovOdd
