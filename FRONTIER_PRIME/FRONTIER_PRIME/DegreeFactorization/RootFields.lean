import FRONTIER_PRIME.SplittingCriterion.Degree

/-! Compare the two fields inside a single ambient number field. The root
of the factor T - 1 in the base polynomial is already rational. -/

namespace FrontierPrime.DF
set_option autoImplicit false

variable {L : Type} [Field L] [NumberField L] {m n : ℕ}

theorem mem_kummer_roots (hm : 0 < m) (hn : 0 < n) (x : L) :
    x ∈ (kummerPolynomial m n).rootSet L ↔ x ^ m = 2 ∨ x ^ n = 1 := by
  have hmon : (kummerPolynomial m n).Monic := by
    unfold kummerPolynomial
    apply (Polynomial.monic_X_pow_sub_C (2 : ℚ) hm.ne').mul
    simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_sub_C (1 : ℚ) hn.ne'
  rw [hmon.mem_rootSet]
  simp [kummerPolynomial, mul_eq_zero, sub_eq_zero]

theorem adjoin_joint (hm : 0 < m) (hn : 0 < n) (z : L) (hz : IsPrimitiveRoot z n) :
    IntermediateField.adjoin ℚ ((kummerPolynomial m n).rootSet L : Set L) =
      (IntermediateField.adjoin
        (IntermediateField.adjoin ℚ ((kummerPolynomial m 1).rootSet L : Set L))
        ({z} : Set L)).restrictScalars ℚ := by
  letI : NeZero n := ⟨hn.ne'⟩
  refine Eq.trans ?_ (IntermediateField.adjoin_adjoin_left ℚ
    ((kummerPolynomial m 1).rootSet L : Set L) ({z} : Set L)).symm
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases (mem_kummer_roots hm hn x).mp hx with ha | hu
    · exact IntermediateField.subset_adjoin ℚ _
        (Or.inl ((mem_kummer_roots hm (by decide : 0 < 1) x).mpr (Or.inl ha)))
    · obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one hu
      rw [← hj]
      have hzmem : z ∈ IntermediateField.adjoin ℚ
          (((kummerPolynomial m 1).rootSet L : Set L) ∪ {z}) :=
        IntermediateField.subset_adjoin ℚ _ (Or.inr (Set.mem_singleton z))
      exact pow_mem hzmem j
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases hx with hb | hz'
    · rcases (mem_kummer_roots hm (by decide : 0 < 1) x).mp hb with ha | hu
      · exact IntermediateField.subset_adjoin ℚ _
          ((mem_kummer_roots hm hn x).mpr (Or.inl ha))
      · rw [pow_one] at hu
        rw [hu]
        exact one_mem _
    · have h : x = z := Set.mem_singleton_iff.mp hz'
      rw [h]
      exact IntermediateField.subset_adjoin ℚ _
        ((mem_kummer_roots hm hn z).mpr (Or.inr hz.pow_eq_one))

/-- Fixing the entire radical fiber suffices to fix the field it generates. -/
theorem fixes_base (hm : 0 < m) (σ : L ≃ₐ[ℚ] L)
    (h : ∀ b : L, b ^ m = 2 → σ b = b) :
    ∀ b ∈ IntermediateField.adjoin ℚ ((kummerPolynomial m 1).rootSet L : Set L), σ b = b := by
  refine (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ
    (S := ((kummerPolynomial m 1).rootSet L : Set L)) σ).mpr ?_
  intro b hb
  change σ b = b
  rcases (mem_kummer_roots hm (by decide : 0 < 1) b).mp hb with ha | hu
  · exact h b ha
  · rw [pow_one] at hu
    rw [hu, map_one]

end FrontierPrime.DF
