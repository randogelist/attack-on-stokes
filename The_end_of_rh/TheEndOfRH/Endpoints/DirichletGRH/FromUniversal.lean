import TheEndOfRH.Endpoints.DirichletGRH.Statement
import TheEndOfRH.Endpoints.UniversalRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Literal primitive Dirichlet zero family, independent of every RH hypothesis.
The object carries its conductor, character, and primitivity proof. -/
def literalDirichletFamily : UniversalCompletedLFamily where
  Object := PrimitiveDirichletFactor
  nontrivialZero := fun D ρ => InCriticalStrip ρ ∧ D.value ρ = 0

/-- Direct restriction to literal primitive GRH: no cyclotomic factorization,
no RH-level bridge, and no admitted endpoint is needed. -/
theorem DIRICHLET_GRH_OF_UNIVERSAL_COVER
    (U : UniversalCompletedLFamily)
    (C : ZeroCover literalDirichletFamily U)
    (h : UNIVERSAL_RH U) : DIRICHLET_GRH := by
  intro q _ χ hp ρ hlo hhi hz
  let D : PrimitiveDirichletFactor :=
    ⟨q, inferInstance, χ, hp⟩
  have hd : literalDirichletFamily.nontrivialZero D ρ := by
    exact ⟨⟨hlo, hhi⟩, hz⟩
  obtain ⟨M, hM⟩ := C D ρ hd
  exact h M ρ hM

/-- Fix this extension BEFORE assuming Master. This construction creates
the genuine Dirichlet sector; it does not extend an existing Master proof. -/
def withLiteralDirichlet (U : UniversalCompletedLFamily) :
    UniversalCompletedLFamily where
  Object := U.Object ⊕ PrimitiveDirichletFactor
  nontrivialZero := fun L ρ =>
    match L with
    | Sum.inl A => U.nontrivialZero A ρ
    | Sum.inr D => literalDirichletFamily.nontrivialZero D ρ

theorem literalDirichlet_cover (U : UniversalCompletedLFamily) :
    ZeroCover literalDirichletFamily (withLiteralDirichlet U) := by
  intro D ρ hD
  exact ⟨Sum.inr D, hD⟩

theorem originalFamily_cover (U : UniversalCompletedLFamily) :
    ZeroCover U (withLiteralDirichlet U) := by
  intro L ρ hL
  exact ⟨Sum.inl L, hL⟩

/-- The extension requires no Dirichlet arithmetic factorization provider.
The hypothesis is the Universal RH conclusion on the EXTENDED family. -/
theorem EXTENDED_UNIVERSAL_TO_LITERAL_DIRICHLET
    (U : UniversalCompletedLFamily) (h : UNIVERSAL_RH (withLiteralDirichlet U)) :
    DIRICHLET_GRH :=
  DIRICHLET_GRH_OF_UNIVERSAL_COVER (withLiteralDirichlet U)
    (literalDirichlet_cover U) h

end TheEndOfRH
