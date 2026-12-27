import OldroydBConcentration.Spine.Universal

/-! Arithmetic progressions forced by positive mass on long runs. -/

namespace OldroydBConcentration
open Finset
open scoped Classical

private theorem longMass_witness {N D H : ℕ} {x : ℕ → ℝ}
    (hm : longMass N x D H ≠ 0) :
    ∃ n ∈ Icc 1 N, x n ≠ 0 ∧
      ∃ J ∈ runs N n x, D ≤ J.card ∧ ∃ i ∈ J, H*n < i := by
  by_contra h
  apply hm
  unfold longMass
  apply sum_eq_zero
  intro n hn
  by_cases hn' : x n = 0
  · rw [hn', zero_mul]
  refine mul_eq_zero.mpr (Or.inr ?_)
  apply sum_eq_zero
  intro J hJ
  exact if_neg (fun hp => h ⟨n, hn, hn', J, hJ, hp⟩)

/-- The last D terms of a contributing run form a positive progression
whose step is active and whose last index exceeds H times the step. -/
theorem longMass_progression {N D H : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (hD : 0 < D) (hm : 0 < longMass N x D H) :
    ∃ n a : ℕ, 0 < n ∧ n ≤ N ∧ 0 < x n ∧ 0 < a ∧
      (∀ k < D, 0 < x (a+k*n)) ∧ H*n < a+(D-1)*n ∧ a+(D-1)*n ≤ N := by
  obtain ⟨n, hn, hxn, J, hJ, hsize, i, hi, hfar⟩ := longMass_witness hm.ne'
  obtain ⟨hnpos, hnle⟩ := mem_Icc.mp hn
  obtain ⟨b, l, hb, _, hform, hactive, _⟩ := run_spec N n x hnpos cut hJ
  rw [hform] at hsize hi
  have hlen : D ≤ l := by
    simpa only [card_range] using hsize.trans card_image_le
  obtain ⟨k, hk, hki⟩ := mem_image.mp hi
  have hklt := mem_range.mp hk
  change b + k*n = i at hki
  let a := b + (l-D)*n
  have hstep (j : ℕ) : a+j*n = b+(l-D+j)*n := by
    dsimp [a]
    rw [Nat.add_mul, Nat.add_assoc]
  have htail (j : ℕ) (hj : j < D) : 0 < x (a+j*n) := by
    rw [hstep]
    exact lt_of_le_of_ne (hx _) (hactive (l-D+j) (by omega)).symm
  refine ⟨n, a, hnpos, hnle, lt_of_le_of_ne (hx n) hxn.symm,
    by dsimp [a]; omega, htail, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right n (show k ≤ l-D+(D-1) by omega)
    rw [hstep]
    omega
  · by_contra! h
    exact (htail (D-1) (by omega)).ne' (cut _ h)

/-- A support interval of ratio at most H excludes every contributing run. -/
theorem longMass_eq_zero_of_support {N D H m M : ℕ} {x : ℕ → ℝ}
    (cut : ∀ i, N < i → x i = 0)
    (supp : ∀ i, 0 < i → x i ≠ 0 → m ≤ i ∧ i ≤ M)
    (hwidth : M ≤ H*m) : longMass N x D H = 0 := by
  by_contra hm
  obtain ⟨n, hn, hxn, J, hJ, _, i, hi, hfar⟩ := longMass_witness hm
  have hnpos : 0 < n := (mem_Icc.mp hn).1
  have hmn := (supp n hnpos hxn).1
  obtain ⟨b, l, _, _, hform, hactive, _⟩ := run_spec N n x hnpos cut hJ
  rw [hform] at hi
  obtain ⟨k, hk, hki⟩ := mem_image.mp hi
  change b + k*n = i at hki
  have hxi : x i ≠ 0 := by
    rw [← hki]
    exact hactive k (mem_range.mp hk)
  have hiM := (supp i (by omega) hxi).2
  exact (not_lt_of_ge (hiM.trans (hwidth.trans (Nat.mul_le_mul_left H hmn)))) hfar

end OldroydBConcentration
