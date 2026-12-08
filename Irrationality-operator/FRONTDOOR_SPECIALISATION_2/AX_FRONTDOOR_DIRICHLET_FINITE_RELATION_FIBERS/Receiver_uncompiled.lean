import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Contracts_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.«main-endpoints».Endpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.«main-endpoints».Endpoint_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Contract_uncompiled

/-! Frozen AX06 receiver, shared by the native candidate and the conditional
adapter. The public proposition is unchanged. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

/-- AX06: the exact finite-fiber bridge, with unchanged public type. -/
def AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS
    (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  DirichletShiftLeadingCoefficient →
    AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY →
    AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE →
    ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
      DirichletFiniteRelationFibers b σ K

end NumberTheory.FrontdoorSpecialisation2
