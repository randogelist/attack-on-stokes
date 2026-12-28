import HilbertXII.Reductions.Spine.Marker
import HilbertXII.Reductions.Spine.Counts
import HilbertXII.Dirichlet.Spine.Descent
import HilbertXII.Dirichlet.Spine.Family
import HilbertXII.Dirichlet.Spine.Energy

/-! Equations (198)–(201). The existing assembly at M=1 has precisely
unit weights. Its Fourier proof uses no radix estimate. -/

noncomputable section
namespace HilbertXII.Reductions
open HilbertXII.Dirichlet
open scoped IsMulCommutative

section Assembly
variable {G Ω : Type*} [CommGroup G] [Fintype G] {l : ℕ}
    {U : Fin l → G → ℂ} {label : (G →* ℂˣ) → Ω} {seed : Fin l → Ω}

theorem centered_sum (U : Fin l → G → ℂ) (g : G) :
    assemble 1 U g = (Fintype.card G : ℂ)⁻¹ +
      ∑ i, (U i g - (Fintype.card G : ℂ)⁻¹ * ∑ t, U i t) := by
  simp [assemble]

theorem selected_mode
    (hs : ∀ i χ, mode χ (U i) ≠ 0 ↔ label χ = seed i)
    (hi : Function.Injective seed) {χ : G →* ℂˣ} (hn : χ ≠ 1)
    {i : Fin l} (he : label χ = seed i) :
    mode χ (assemble 1 U) = mode χ (U i) := by
  classical
  rw [mode_assemble 1 U hn]
  simp only [Nat.cast_one, one_pow, inv_one, one_mul]
  refine Finset.sum_eq_single i ?_ (fun h => False.elim (h (Finset.mem_univ _)))
  intro j _ hj
  by_contra h
  exact hj (hi (((hs j χ).mp h).symm.trans he))

theorem sparse_full
    (hs : ∀ i χ, mode χ (U i) ≠ 0 ↔ label χ = seed i)
    (hi : Function.Injective seed)
    (hc : ∀ χ, χ ≠ 1 → ∃ i, label χ = seed i) (χ : G →* ℂˣ) :
    mode χ (assemble 1 U) ≠ 0 := by
  by_cases hn : χ = 1
  · rw [hn, mode_one, assemble_sum]
    exact one_ne_zero
  obtain ⟨i, he⟩ := hc χ hn
  rw [selected_mode hs hi hn he]
  exact (hs i χ).mpr he

theorem sparse_separates
    (hs : ∀ i χ, mode χ (U i) ≠ 0 ↔ label χ = seed i)
    (hi : Function.Injective seed)
    (hc : ∀ t : G, t ≠ 1 → ∃ χ : G →* ℂˣ, χ t ≠ 1 ∧ ∃ i, label χ = seed i) :
    ModeSeparation (assemble 1 U) := by
  intro t ht
  by_contra hn
  obtain ⟨χ, hχ, i, he⟩ := hc t hn
  have hne : χ ≠ 1 := by
    intro h
    exact hχ (by simp [h])
  apply hχ
  apply ht χ
  rw [selected_mode hs hi hne he]
  exact (hs i χ).mpr he

end Assembly

section Field
variable {K H : Type*} [Field K] [Field H] [Algebra K H]
  [FiniteDimensional K H] [IsAbelianGalois K H]

theorem adjoin_of_separation (ι : H →+* ℂ) (z : H)
    (hs : ModeSeparation (orbit K ι z)) :
    IntermediateField.adjoin K ({z} : Set H) = ⊤ := by
  let L := IntermediateField.adjoin K ({z} : Set H)
  have hsub : L.fixingSubgroup ≤ (⊤ : IntermediateField K H).fixingSubgroup := by
    intro t ht
    have hz : t z = z := (IntermediateField.mem_fixingSubgroup_iff L t).mp ht z
      (IntermediateField.mem_adjoin_simple_self K z)
    have hdiff : (fun g => orbit K ι z (t * g) - orbit K ι z g) = fun _ => 0 := by
      funext g
      rw [mul_comm t g]
      change ι (g (t z)) - ι (g z) = 0
      rw [hz, sub_self]
    have he : t⁻¹ = 1 := by
      apply hs
      intro χ hχ
      have hm := mode_translation_sub χ (orbit K ι z) t
      rw [hdiff, show mode χ (fun _ => 0) = 0 by simp [mode]] at hm
      exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hm.symm).resolve_right hχ))
    have ht1 : t = 1 := by simpa using congrArg Inv.inv he
    rw [ht1]
    exact Subgroup.one_mem _
  have h : (⊤ : IntermediateField K H) ≤ IntermediateField.fixedField L.fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).mpr hsub
  rw [IsGalois.fixedField_fixingSubgroup] at h
  exact top_unique h

end Field
end HilbertXII.Reductions
end
