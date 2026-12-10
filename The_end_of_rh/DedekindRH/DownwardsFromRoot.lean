import DedekindRH.LiteralCoverage
import GaloisDedekindRH.FromAllFields
import AbelianDedekindRH.FromGalois
import FiniteHeckeGRH.FromRepresentedDedekind
import ArtinRH.FromFiniteHecke
import DirichletGRH.FromAbelianDedekind
import CharacterRH.FromDirichlet
import RiemannHypothesis.FromDirichlet

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly
open TheEndOfRH

/-- Read the literal continuation law into its canonical function family.
This is a same-endpoint identification, not an upward RH implication. -/
theorem ALL_FIELD_DEDEKIND_TO_LITERAL_FAMILY
    (h : ALL_FIELD_DEDEKIND_RH) :
    REPRESENTED_DEDEKIND_RH literalDedekindFamily := by
  intro L ρ hz
  change InCriticalStrip ρ ∧ L.val ρ = 0 at hz
  obtain ⟨K, f, nf, D, hD⟩ := L.property
  letI : Field K := f
  letI : NumberField K := nf
  have hzero : D.value ρ = 0 := by
    rw [hD]
    exact hz.2
  exact (h K).2 D ρ hz.1 hzero

/-- Continuation existence is already contained in the literal endpoint. -/
theorem ALL_FIELD_DEDEKIND_TO_CONTINUATIONS
    (h : ALL_FIELD_DEDEKIND_RH) : AllDedekindContinuationsExist := by
  intro K _ _
  exact (h K).1

/-- Only Dedekind RH and its downward descendants; no Universal,
Grand, general Hecke, motivic or certificate endpoint is a field. -/
structure DedekindDownstreamResults (H : StripLFamily)
    (A : ArtinOrderFamily) : Prop where
  allFieldDedekind : ALL_FIELD_DEDEKIND_RH
  representedDedekind : REPRESENTED_DEDEKIND_RH literalDedekindFamily
  galoisDedekind : GALOIS_DEDEKIND_RH
  abelianDedekind : ABELIAN_DEDEKIND_RH
  finiteHecke : FINITE_HECKE_GRH H
  artin : FINITE_IMAGE_ARTIN_RH A
  dirichlet : DIRICHLET_GRH
  character : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → CHARACTER_RH χ
  riemann : CLASSICAL_RH

/-- Parameterized receiving theorem with the actual Dedekind endpoint
as the only RH-level hypothesis. The three arithmetic providers
remain explicit. This module imports no new research axiom. -/
theorem DEDEKIND_DOWNWARDS_CHAIN
    (H : StripLFamily) (A : ArtinOrderFamily)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (B : BrauerOrderSupply H A)
    (C : CyclotomicFactorizationSupply)
    (h : ALL_FIELD_DEDEKIND_RH) : DedekindDownstreamResults H A := by
  have hd := ALL_FIELD_DEDEKIND_TO_LITERAL_FAMILY h
  have hg := ALL_FIELD_TO_GALOIS h
  have ha := GALOIS_TO_ABELIAN hg
  have hf := DEDEKIND_TO_FINITE_HECKE literalDedekindFamily H P hd
  have hart := FINITE_HECKE_TO_ARTIN H A B hf
  have hdir := ABELIAN_TO_DIRICHLET C ha
  exact {
    allFieldDedekind := h
    representedDedekind := hd
    galoisDedekind := hg
    abelianDedekind := ha
    finiteHecke := hf
    artin := hart
    dirichlet := hdir
    character := fun _ _ χ hp => DIRICHLET_TO_CHARACTER hdir χ hp
    riemann := DIRICHLET_TO_RIEMANN hdir }

end TheEndOfRH
