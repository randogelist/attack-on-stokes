import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTTest

/-! The moment test only requires expansions for nonprincipal primitive
characters actually present in the packet. Conductor one uses the
principal xi witness. No sharp-cutoff or all-character premise is used. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTLocal
open TheEndOfRH Filter AHVR.PrimeReconstruction AHVRPNTAtoms AHVRPNTTest
open scoped Topology CompactlySupported

def Expansion (D : PrimitiveDirichletFactor) : Prop :=
  letI := D.nonzero
  D.character ≠ 1 → ∃ (ι : Type) (γ : ι → ℝ),
    AHVR.HasRegularizedExpansion (AHVR.characterResponse D.character) γ

theorem witness (D : PrimitiveDirichletFactor) (h : Expansion D) :
    letI := D.nonzero
    ∃ (ι : Type) (γ : ι → ℝ), AHVR.CharacterWitness D.character ι γ := by
  classical
  rcases D with ⟨q,hq,χ,hp⟩
  letI := hq
  change χ ≠ 1 → ∃ (ι : Type) (γ : ι → ℝ),
    AHVR.HasRegularizedExpansion (AHVR.characterResponse χ) γ at h
  change ∃ (ι : Type) (γ : ι → ℝ), AHVR.CharacterWitness χ ι γ
  by_cases he : χ = 1
  · subst χ
    have hu : q = 1 := by
      have hc := (DirichletCharacter.isPrimitive_def _).mp hp
      rw [DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst q
    exact ⟨_,AHVR.xiOrdinate,AHVR.principal_character_ahvr⟩
  · obtain ⟨ι,γ,hγ⟩ := h he
    exact ⟨ι,γ,AHVR.characterWitness_of_poisson
      (AHVR.poissonIdentity_of_characterExpansion hp hγ)⟩

theorem reconstruct (D : PrimitiveDirichletFactor) (h : Expansion D) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X => moments D X f) atTop (𝓝 (packetCount D f)) := by
  letI := D.nonzero
  obtain ⟨ι,γ,w⟩ := witness D h
  simpa only [moments, packetCount, primeMomentResponse_eq_taylorResponse D.character D.primitive]
    using AHVR.zeroCountingMeasure_from_taylorPrimePowers_of_witness D.character D.primitive w f

variable {n : ℕ} (D : Fin n → PrimitiveDirichletFactor) (e : Fin n → ℤ)

theorem packet (h : ∀ i, Expansion (D i)) : Reconstruct D moments :=
  fun i f => reconstruct (D i) (h i) f

theorem test_iff (h : ∀ i, Expansion (D i)) :
    Test D e moments ↔ ∀ t, 0 ≤ mass D e t :=
  (criterion D e (packet D h)).symm

theorem principal_iff (hp : ∀ i, (D i).character = 1) :
    Test D e moments ↔ ∀ t, 0 ≤ mass D e t :=
  test_iff D e (fun i hn => False.elim (hn (hp i)))

#print axioms witness
#print axioms reconstruct
#print axioms test_iff
#print axioms principal_iff
end Secondgen.Admission.OddURH.AHVRPNTLocal
