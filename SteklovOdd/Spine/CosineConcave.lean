import Spine.BandMatrix
import Spine.CosineFraction
import Spine.Concavity

/-! The first matrix section has a closed profile and strictly negative
curvature on the open fraction interval. -/

namespace SteklovOdd

theorem hasDerivAt_cosineFraction (x : ℝ) :
    HasDerivAt cosineFraction (1 + Real.cos (Real.pi * x)) x := by
  unfold cosineFraction
  have he : 1 + Real.cos (Real.pi * x) * (Real.pi * 1) / Real.pi = 1 + Real.cos (Real.pi * x) := by
    rw [mul_one, mul_div_cancel_right₀ _ Real.pi_pos.ne']
  rw [← he]
  exact (hasDerivAt_id' x).add (((hasDerivAt_id' x).const_mul Real.pi).sin.div_const Real.pi)

theorem cosineFraction_deriv2 (x : ℝ) :
    deriv (deriv cosineFraction) x = -Real.sin (Real.pi * x) * Real.pi := by
  have hd : deriv cosineFraction = fun t => 1 + Real.cos (Real.pi * t) :=
    funext fun t => (hasDerivAt_cosineFraction t).deriv
  rw [hd]
  simpa only [mul_one] using
    ((((hasDerivAt_id' x).const_mul Real.pi).cos).const_add (1 : ℝ)).deriv

theorem cosineFraction_strictConcave :
    StrictConcaveOn ℝ (Set.Icc 0 1) cosineFraction := by
  have hc : Continuous cosineFraction :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cosineFraction x).continuousAt
  apply reciprocal_strictConcaveOn hc.continuousOn
  intro x hx
  have hp : Real.pi * x < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 Real.pi_pos
  rw [cosineFraction_deriv2]
  exact mul_neg_of_neg_of_pos
    (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) hp)) Real.pi_pos

theorem matrixMass_one {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (v : Fin 1 → ℝ) :
    matrixMass α v = cosineFraction α * matrixEnergy v := by
  have he : bandEntry α 0 0 = cosineFraction α * Real.pi := by
    rw [cosineFraction, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne', mul_comm α]
    simpa using (band_gram ha (Finsupp.single 0 1)).symm.trans (cosine_single_mass ha)
  simp only [matrixMass, matrixEnergy, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero,
    mul_zero, zero_add, one_mul, he]
  ring

theorem matrixProfile_one {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    matrixProfile 1 α = cosineFraction α := by
  have hn := bandValues_nonempty 1 α
  have hb := bandValues_bdd 1 α
  rw [bandValues_eq_matrixRange 1 ha] at hn hb
  apply le_antisymm
  · refine csSup_le hn ?_
    rintro q ⟨v, rfl⟩
    rw [matrixRatio, matrixMass_one ha]
    by_cases h : matrixEnergy v = 0
    · rw [h, div_zero]
      exact (cosineFraction_bounds ha).1.le
    · exact (mul_div_cancel_right₀ _ h).le
  · refine le_csSup hb ⟨fun _ => 1, ?_⟩
    have he : matrixEnergy (fun _ : Fin 1 => 1) ≠ 0 := by
      simpa only [matrixEnergy, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero,
        mul_zero, zero_add, one_pow, mul_one] using Real.pi_pos.ne'
    rw [matrixRatio, matrixMass_one ha, mul_div_cancel_right₀ _ he]

theorem matrixProfile_one_strictConcave :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (matrixProfile 1) := by
  have h := cosineFraction_strictConcave.subset Set.Ioo_subset_Icc_self (convex_Ioo _ _)
  exact h.congr (fun _ ha => (matrixProfile_one ha).symm)

end SteklovOdd
