import OZDI_FIXED_PAIR_RECOVERY.Spine.Stabilizer

/-! Numerical endpoints for the two fixed lists of zeta derivatives. -/

noncomputable section
namespace OZDI.FixedPair

/-- Deleting any finite beginning from the two lists leaves the generated
subfield unchanged. The two cutoffs need not be equal. -/
theorem tails_eq (k u v : ℕ) (hk : 0 < k) :
    tailField k u v = tailField k 0 1 :=
  tails_of_rigid k u v (rigid_of_germ k (reflection_germ k hk))

/-- The same argument recovers the square of π, even for k > 1. -/
theorem pi_sq_mem_tail (k u v : ℕ) (hk : 0 < k) :
    (Real.pi : ℂ)^2 ∈ tailField k u v := by
  rw [tails_eq k u v hk]
  apply mem_of_fixed
  intro σ hσ
  have hx (τ : ℂ ≃+* ℂ) (hτ : ∀ z : ℂ, z ∈ tailField k 0 1 → τ z = z) :
      TangentLimit τ := by
    have hu : Changes τ (A k) 0 := by
      intro i
      simpa using hτ _ (A_mem _ k i (pos_mem k 0 1 i (by omega)))
    have hv : Changes τ (B k) 0 := by
      intro i
      simpa using hτ _ (B_mem _ k i (neg_mem k 0 1 i (by omega)))
    obtain ⟨P,hP,h⟩ := grid_exists k (reflection_germ k hk) τ 0 0 hu hv
    exact phase_limit k τ 0 0 P hP h
  refine theta_fixed σ (hx σ hσ) (hx σ.symm ?_)
  intro z hz
  apply σ.injective
  rw [σ.apply_symm_apply, hσ z hz]

/-- Full numerical field equality for a fixed positive odd point and its reflection. -/
theorem OZDI_FIXED_PAIR_RECOVERY (k u v : ℕ) (hk : 0 < k) :
    tailField k u v = tailField k 0 1 ∧ tailField k u v = referenceField k :=
  ⟨tails_eq k u v hk, (tails_eq k u v hk).trans (le_antisymm (full_le_reference k hk)
    (reference_le_full k hk (pi_sq_mem_tail k 0 1 hk)))⟩

theorem odd_zeta_mem_tail (k u v j : ℕ) (hk : 0 < k) (hj : 0 < j) :
    riemannZeta (2 * (j : ℂ) + 1) ∈ tailField k u v := by
  rw [(OZDI_FIXED_PAIR_RECOVERY k u v hk).2]
  apply Subfield.subset_closure
  exact Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩))

end OZDI.FixedPair
