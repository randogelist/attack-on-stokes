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

/-- Drop any two finite sets of raw derivative orders, possibly nonconsecutive. -/
def retainedField (k : ℕ) (I J : Finset ℕ) : Subfield ℂ :=
  Subfield.closure {z | (∃ i : ℕ, i ∉ I ∧ pos k i = z) ∨
    (∃ i : ℕ, i + 1 ∉ J ∧ negJet k i = z)}

theorem finite_deletion (k : ℕ) (hk : 0 < k) (I J : Finset ℕ) :
    retainedField k I J = referenceField k := by
  let u := I.sup id + 1
  let v := J.sup id + 1
  have lower : tailField k u v ≤ retainedField k I J := by
    apply Subfield.closure_le.mpr
    rintro z (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · apply Subfield.subset_closure
      refine Or.inl ⟨i, ?_, rfl⟩
      intro hx
      have hh : i ≤ I.sup id := Finset.le_sup (f := id) hx
      exact (Nat.not_lt_of_le hh) hi
    · apply Subfield.subset_closure
      refine Or.inr ⟨i, ?_, rfl⟩
      intro hx
      have hh : i+1 ≤ J.sup id := Finset.le_sup (f := id) hx
      exact (Nat.not_lt_of_le hh) hi
  have upper : retainedField k I J ≤ tailField k 0 1 := by
    apply Subfield.closure_le.mpr
    rintro z (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩)
    · exact pos_mem k 0 1 i (by omega)
    · exact neg_mem k 0 1 i (by omega)
  rw [(OZDI_FIXED_PAIR_RECOVERY k u v hk).2] at lower
  rw [(OZDI_FIXED_PAIR_RECOVERY k 0 1 hk).2] at upper
  exact le_antisymm upper lower

/-- At the single pair 3 and -2 every positive odd zeta value above
the pole is retained, no matter which finitely many orders are removed. -/
theorem three_neg_two (I J : Finset ℕ) (j : ℕ) (hj : 0 < j) :
    riemannZeta (2 * (j : ℂ) + 1) ∈
      Subfield.closure {z : ℂ |
        (∃ i : ℕ, i ∉ I ∧ iteratedDeriv i riemannZeta 3 = z) ∨
        (∃ i : ℕ, i+1 ∉ J ∧ iteratedDeriv (i+1) riemannZeta (-2) = z)} := by
  have hm : riemannZeta (2 * (j : ℂ) + 1) ∈ retainedField 1 I J := by
    rw [finite_deletion 1 (by decide) I J]
    apply Subfield.subset_closure
    exact Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩))
  unfold retainedField pos negJet at hm
  rw [show 2 * ((1 : ℕ) : ℂ) + 1 = 3 by norm_num,
    show -(2 * ((1 : ℕ) : ℂ)) = -2 by norm_num] at hm
  exact hm

/-- The order bounds here are on raw derivatives at the two points. -/
def boundedField (k u v N : ℕ) : Subfield ℂ :=
  Subfield.closure {z | (∃ i : ℕ, u ≤ i ∧ i ≤ N ∧ pos k i = z) ∨
    (∃ i : ℕ, v ≤ i+1 ∧ i+1 ≤ N ∧ negJet k i = z)}

theorem bounded_mono (k u v : ℕ) : Monotone (boundedField k u v) := by
  intro m n h
  apply Subfield.closure_le.mpr
  rintro z (⟨i,hi,hi',rfl⟩ | ⟨i,hi,hi',rfl⟩)
  · apply Subfield.subset_closure
    exact Or.inl ⟨i,hi,hi'.trans h,rfl⟩
  · apply Subfield.subset_closure
    exact Or.inr ⟨i,hi,hi'.trans h,rfl⟩

/-- Each number is obtained at a finite upper order, even after imposing
arbitrarily large lower cutoffs. No uniform effective upper bound is asserted. -/
theorem finite_order (k u v : ℕ) (hk : 0 < k) {x : ℂ} (hx : x ∈ referenceField k) :
    ∃ N : ℕ, x ∈ boundedField k u v N := by
  have hd : Directed (· ≤ ·) (boundedField k u v) :=
    fun m n => ⟨max m n, bounded_mono k u v (le_max_left _ _),
      bounded_mono k u v (le_max_right _ _)⟩
  have hle : tailField k u v ≤ ⨆ N, boundedField k u v N := by
    apply Subfield.closure_le.mpr
    rintro z (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · apply (Subfield.mem_iSup_of_directed hd).mpr
      refine ⟨i, ?_⟩
      apply Subfield.subset_closure
      exact Or.inl ⟨i,hi,le_rfl,rfl⟩
    · apply (Subfield.mem_iSup_of_directed hd).mpr
      refine ⟨i+1, ?_⟩
      apply Subfield.subset_closure
      exact Or.inr ⟨i,hi,le_rfl,rfl⟩
  rw [(OZDI_FIXED_PAIR_RECOVERY k u v hk).2] at hle
  exact (Subfield.mem_iSup_of_directed hd).mp (hle hx)

/-- One finite block suffices simultaneously for an entire finite target set. -/
theorem finite_block (k u v : ℕ) (hk : 0 < k) (S : Finset ℂ)
    (hS : ∀ x ∈ S, x ∈ referenceField k) :
    ∃ N : ℕ, ∀ x ∈ S, x ∈ boundedField k u v N := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨n,hn⟩ := finite_order k u v hk (hS x (Finset.mem_insert_self _ _))
    obtain ⟨m,hm⟩ := ih (fun y hy => hS y (Finset.mem_insert_of_mem hy))
    refine ⟨max n m, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact bounded_mono k u v (le_max_left _ _) hn
    · exact bounded_mono k u v (le_max_right _ _) (hm y hy)

end OZDI.FixedPair

#print axioms OZDI.FixedPair.OZDI_FIXED_PAIR_RECOVERY
#print axioms OZDI.FixedPair.three_neg_two
#print axioms OZDI.FixedPair.finite_block
