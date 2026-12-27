import Statements
import UniversalRH.CanonicalFamily
import UniversalRH.Statement

/-! Separate the two literal Dirichlet tags from the remaining marks.
The represented family data stay arbitrary throughout. -/
set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet

open LanglandsAssembly TheEndOfRH

/-- The project and compact statements have the same quantifiers and normalization. -/
theorem dirichlet_iff_primitive :
    TheEndOfRH.DIRICHLET_GRH ↔ PrimitiveDirichletLZerosOnLine := Iff.rfl

def markedAt (U : UniversalCompletedLFamily) (z : ℂ) : Prop :=
  ∃ L : U.Object, U.nontrivialZero L z

theorem line_iff_marked (U : UniversalCompletedLFamily) :
    UNIVERSAL_RH U ↔ ∀ z : ℂ, markedAt U z → z.re = 1/2 := by
  constructor
  · rintro h z ⟨L,hL⟩
    exact h L z hL
  · intro h L z hL
    exact h z ⟨L,hL⟩

/-- Unpack the modulus, the instance witnessing its positivity, and primitivity. -/
theorem literal_iff :
    UNIVERSAL_RH literalDirichletFamily ↔ PrimitiveDirichletLZerosOnLine := by
  constructor
  · intro h q hq χ hp z hlo hhi hz
    let D : PrimitiveDirichletFactor := ⟨q,hq,χ,hp⟩
    have hd : literalDirichletFamily.nontrivialZero D z := ⟨⟨hlo,hhi⟩,hz⟩
    exact h D z hd
  · intro h
    change ∀ D : PrimitiveDirichletFactor, ∀ z : ℂ,
      InCriticalStrip z ∧ D.value z = 0 → z.re = 1/2
    intro D z hz
    letI : NeZero D.modulus := D.nonzero
    exact h D.modulus D.character D.primitive z hz.1.1 hz.1.2 hz.2

/-- Five predicates remain after the literal Dedekind override.
Grand uses its own marking, without an extra strip restriction. -/
def remaining (F : RHFamilyData) (z : ℂ) : Prop :=
  markedAt (grandMarked F.grand) z ∨
  markedAt F.hecke.marked z ∨
  markedAt (dedekindMarked literalDedekindFamily) z ∨
  markedAt F.finiteHecke.marked z ∨
  markedAt F.motivic.marked z

/-- Pointwise equality of zero predicates, preserving all eight tags.
The two Dirichlet tags coincide, as do the two Dedekind tags. -/
theorem root_marks (F : RHFamilyData) (z : ℂ) :
    markedAt (canonicalDownwardFamily literalDirichletFamily
      { F with dedekind := literalDedekindFamily }) z ↔
    markedAt literalDirichletFamily z ∨ remaining F z := by
  let V := downwardTagFamily literalDirichletFamily
    { F with dedekind := literalDedekindFamily }
  change (∃ L : (Σ i : DownwardFamilyTag, (V i).Object),
    (V L.1).nontrivialZero L.2 z) ↔ _
  unfold remaining
  constructor
  · rintro ⟨⟨i,L⟩,hL⟩
    cases i with
    | original => exact Or.inl ⟨L,hL⟩
    | grand => exact Or.inr (Or.inl ⟨L,hL⟩)
    | generalHecke => exact Or.inr (Or.inr (Or.inl ⟨L,hL⟩))
    | representedDedekind => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L,hL⟩)))
    | literalDedekind => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L,hL⟩)))
    | finiteHecke => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨L,hL⟩))))
    | dirichlet => exact Or.inl ⟨L,hL⟩
    | motivic => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨L,hL⟩))))
  · rintro (⟨L,hL⟩ | ⟨L,hL⟩ | ⟨L,hL⟩ | ⟨L,hL⟩ | ⟨L,hL⟩ | ⟨L,hL⟩)
    · exact ⟨⟨.dirichlet,L⟩,hL⟩
    · exact ⟨⟨.grand,L⟩,hL⟩
    · exact ⟨⟨.generalHecke,L⟩,hL⟩
    · exact ⟨⟨.literalDedekind,L⟩,hL⟩
    · exact ⟨⟨.finiteHecke,L⟩,hL⟩
    · exact ⟨⟨.motivic,L⟩,hL⟩

/-- Exact reduction for every represented family F. No family-data instance
or analytic zero-location theorem is supplied here. -/
theorem root_split (F : RHFamilyData) :
    UNIVERSAL_RH (canonicalDownwardFamily literalDirichletFamily
      { F with dedekind := literalDedekindFamily }) ↔
    PrimitiveDirichletLZerosOnLine ∧ (∀ z : ℂ, remaining F z → z.re = 1/2) := by
  rw [line_iff_marked, ← literal_iff, line_iff_marked literalDirichletFamily]
  constructor
  · intro h
    exact ⟨fun z hz => h z ((root_marks F z).mpr (Or.inl hz)),
      fun z hz => h z ((root_marks F z).mpr (Or.inr hz))⟩
  · rintro ⟨hd,hr⟩ z hz
    exact ((root_marks F z).mp hz).elim (hd z) (hr z)

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
