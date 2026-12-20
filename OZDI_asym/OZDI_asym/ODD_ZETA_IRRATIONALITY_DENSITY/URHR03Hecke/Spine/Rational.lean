import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.main

/-!
The finite-order degree-one part over the rationals. A single field label
stands for ℚ. Only degree one has objects, with their actual primitive
Dirichlet functions. Nonprimitive presentations enter via their conductors.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.R03

open LanglandsAssembly TheEndOfRH Infrastructure

def rational : GrandRHArithmeticSkeleton.AutomorphicUniverse where
  NumberField := Unit
  Cuspidal := fun _ n => {_d : PrimitiveDirichletFactor // n = 1}
  standardL := fun _ _ π => π.val.value

def primitiveRep (d : PrimitiveDirichletFactor) : rational.Cuspidal () 1 :=
  ⟨d, rfl⟩

theorem rational_grand : GrandRHArithmeticSkeleton.GRAND_RH_on rational := by
  intro K n _ π s hlo hhi hz
  change {_d : PrimitiveDirichletFactor // n = 1} at π
  exact literal_dirichlet_line π.val s ⟨⟨hlo, hhi⟩, hz⟩

theorem rational_model_iff (H : StripLFamily) :
    O04.GL1Model H rational ↔ ∀ L, WX03.RationalAt H L := by
  constructor
  · intro model L
    obtain ⟨K, π, matchL⟩ := model L
    change {_d : PrimitiveDirichletFactor // (1 : ℕ) = 1} at π
    exact ⟨π.val, matchL⟩
  · intro h L
    obtain ⟨d, hd⟩ := h L
    exact ⟨(), primitiveRep d, hd⟩

theorem primitive_model : O04.GL1Model WX03.Cyclotomic.primitiveSector rational := by
  intro d
  change PrimitiveDirichletFactor at d
  exact ⟨(), primitiveRep d, WX01.OmitsFactors.of_eq (fun _ _ => rfl)⟩

theorem character_omission {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ d : PrimitiveDirichletFactor, d.modulus = χ.conductor ∧
      WX01.OmitsFactors χ.LFunction (rational.standardL () 1 (primitiveRep d)) :=
  WX01.conductor_model χ

/-- Every character at the chosen positive modulus, including the principal
character and every character induced from a proper divisor. -/
def characterFamily (q : ℕ) [NeZero q] : StripLFamily where
  Object := DirichletCharacter ℂ q
  value := fun χ => χ.LFunction
  holomorphic := by
    intro χ s hs
    have hne : s ≠ 1 := by
      intro he
      have h := hs.2
      rw [he, Complex.one_re] at h
      exact lt_irrefl _ h
    exact (χ.differentiableAt_LFunction s (Or.inl hne)).differentiableWithinAt
  nonzero := by
    intro χ
    obtain ⟨d, _, hd⟩ := WX01.conductor_model χ
    obtain ⟨s, hs, hn⟩ := WX03.Cyclotomic.nonzero d
    exact ⟨s, hs, fun hz => hn ((hd.zero_iff hs).mp hz)⟩

theorem character_model (q : ℕ) [NeZero q] :
    O04.GL1Model (characterFamily q) rational := by
  intro χ
  change DirichletCharacter ℂ q at χ
  obtain ⟨d, _, hd⟩ := character_omission χ
  exact ⟨(), primitiveRep d, hd⟩

theorem rational_sector {H : StripLFamily} (G : LanglandsFamily)
    (h : ∀ L, WX03.RationalAt H L) : Sector H G :=
  O04.sector_of_gl1 ((rational_model_iff H).mpr h) (O04.gl1_of_grand rational_grand)

theorem character_sector (q : ℕ) [NeZero q] (G : LanglandsFamily) :
    Sector (characterFamily q) G :=
  O04.sector_of_gl1 (character_model q) (O04.gl1_of_grand rational_grand)

theorem rational_fixed_cover {H : StripLFamily} (h : O04.GL1Model H rational) :
    WX03.FixedCover H :=
  fun L => WX03.RationalAt.fixed ((rational_model_iff H).mp h L)

end Secondgen.Admission.OddURH.R03

end
