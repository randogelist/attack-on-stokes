import DedekindRH.ResearchAxiom
import DedekindRH.DownwardsFromRoot
import DirichletGRH.Axioms

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.ResearchAxioms.Literal

open LanglandsAssembly
open TheEndOfRH
open TheEndOfRH.ResearchAxioms
open TheEndOfRH.RHAxioms

/-- Literal number-field and Dirichlet consequences, without selecting
any represented automorphic or Artin family. -/
structure LiteralDownstreamResults : Prop where
  dedekind : ALL_FIELD_DEDEKIND_RH
  continuation : AllDedekindContinuationsExist
  galois : GALOIS_DEDEKIND_RH
  abelian : ABELIAN_DEDEKIND_RH
  dirichlet : DIRICHLET_GRH
  character : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → CHARACTER_RH χ
  riemann : CLASSICAL_RH

/-- The literal lower branch uses the admitted Dedekind law and the
existing cyclotomic factorization provider only. No fixed-family
declaration, class-field provider, Brauer provider, or upper RH is
needed for these outputs. -/
theorem RE_DEDEKIND_LITERAL_CLOSURE : LiteralDownstreamResults := by
  have hg := ALL_FIELD_TO_GALOIS RE_DEDEKIND_RH
  have ha := GALOIS_TO_ABELIAN hg
  have hdir := ABELIAN_TO_DIRICHLET RHAX06_CYCLOTOMIC_FACTORIZATION ha
  exact {
    dedekind := RE_DEDEKIND_RH
    continuation := ALL_FIELD_DEDEKIND_TO_CONTINUATIONS RE_DEDEKIND_RH
    galois := hg
    abelian := ha
    dirichlet := hdir
    character := fun _ _ χ hp => DIRICHLET_TO_CHARACTER hdir χ hp
    riemann := DIRICHLET_TO_RIEMANN hdir }

end TheEndOfRH.ResearchAxioms.Literal
