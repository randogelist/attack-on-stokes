import OZDI_NONFULL_DENSITY_EQUIVALENCE.Spine.Relations

/-! Ordered samples with replacement. One polynomial must vanish at every entry. -/

noncomputable section

namespace Secondgen.Admission.Nonfull

variable {ι : Type} {N : ℕ}

def commonSamples (z : Fin N → ι → ℂ) (b D : ℕ) : Finset (Fin b → Fin N) := by
  classical
  exact Finset.univ.filter fun f =>
    ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ i, MvPolynomial.aeval (z (f i)) P = 0

def H (z : Fin N → ι → ℂ) (b D : ℕ) : ℕ := (commonSamples z b D).card

private def inside (S : Finset (Fin N)) (b : ℕ) : Finset (Fin b → Fin N) := by
  classical
  exact Finset.univ.filter fun f => ∀ i, f i ∈ S

private theorem mem_inside (S : Finset (Fin N)) (b : ℕ) (f : Fin b → Fin N) :
    f ∈ inside S b ↔ ∀ i, f i ∈ S := by
  classical
  simp [inside]

private theorem card_inside (S : Finset (Fin N)) (b : ℕ) :
    (inside S b).card = S.card ^ b := by
  classical
  let e : ↥(inside S b) ≃ (Fin b → ↥S) :=
    { toFun := fun f i => ⟨f.val i, (mem_inside S b f.val).mp f.property i⟩
      invFun := fun g => ⟨fun i => (g i).val,
        (mem_inside S b _).mpr (fun i => (g i).property)⟩
      left_inv := by
        intro f
        apply Subtype.ext
        rfl
      right_inv := by
        intro g
        funext i
        apply Subtype.ext
        rfl }
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_congr e

private theorem common_subset (z : Fin N → ι → ℂ) (b D : ℕ) :
    commonSamples z b D ⊆ inside (badSites z) b := by
  classical
  intro f hf
  unfold commonSamples at hf
  obtain ⟨P, hP, _, hv⟩ := (Finset.mem_filter.mp hf).2
  unfold inside
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
  exact (mem_badSites z (f i)).mpr fun h => hP (algebraicIndependent_iff.mp h P (hv i))

theorem sample_upper (z : Fin N → ι → ℂ) (b D : ℕ) :
    H z b D ≤ (badSites z).card ^ b := by
  rw [← card_inside (badSites z) b]
  exact Finset.card_le_card (common_subset z b D)

/-- The cutoff depends on the entire finite prefix. It precedes the sample size. -/
theorem stabilize (z : Fin N → ι → ℂ) :
    ∃ D₀ : ℕ, ∀ b D : ℕ, D₀ ≤ D → H z b D = (badSites z).card ^ b := by
  classical
  obtain ⟨P, hP, hp⟩ := exact_zero_set z
  refine ⟨P.totalDegree, ?_⟩
  intro b D hD
  apply le_antisymm (sample_upper z b D)
  rw [← card_inside (badSites z) b]
  unfold H
  apply Finset.card_le_card
  intro f hf
  unfold inside at hf
  unfold commonSamples
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP, hD,
    fun i => (hp (f i)).mpr ((Finset.mem_filter.mp hf).2 i)⟩

/-- All degrees and arbitrarily large degrees give the same sample test. -/
theorem cofinal_iff (z : Fin N → ι → ℂ) (b : ℕ) :
    (∀ K : ℕ, ∃ D ≥ K, 2 * H z b D ≤ N ^ b) ↔
      2 * (badSites z).card ^ b ≤ N ^ b := by
  constructor
  · intro h
    obtain ⟨D₀, h₀⟩ := stabilize z
    obtain ⟨D, hD, hhalf⟩ := h D₀
    rw [h₀ b D hD] at hhalf
    exact hhalf
  · intro h K
    exact ⟨K, le_rfl, (Nat.mul_le_mul_left 2 (sample_upper z b K)).trans h⟩

theorem all_degrees_iff (z : Fin N → ι → ℂ) (b : ℕ) :
    (∀ D : ℕ, 2 * H z b D ≤ N ^ b) ↔
      2 * (badSites z).card ^ b ≤ N ^ b := by
  constructor
  · intro h
    exact (cofinal_iff z b).mp fun K => ⟨K, le_rfl, h K⟩
  · intro h D
    exact (Nat.mul_le_mul_left 2 (sample_upper z b D)).trans h

end Secondgen.Admission.Nonfull

end
