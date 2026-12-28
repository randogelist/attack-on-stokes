import CanonicalURH.M149Transfer.main
import M149.Converse

/-! Literal machine interface for a joint source environment.
Only the implication out of blank-tape nonhalting is used. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer

def CX_M149 : Prop := ¬ M149.Halts M149.blank

theorem dirichlet_of_machine (hm : CX_M149) : DirichletLine :=
  M149.dirichlet_of_nonhalting hm

variable {D I : Type*} {R : URH.Registry D} {A : Tests D I}

/-- Projected is a post-analytic statement. It includes totality. -/
theorem URH_FROM_PROJECTED (hr : CX_RH) (hm : CX_M149)
    (ht : (ofRegistry R).Projected) : URH.Canonical R :=
  native_of_projected hr (dirichlet_of_machine hm) ht

/-- Arithmetic transfer for supplied registry and analytic attachments. -/
theorem URH_FROM_M149_83 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R))
    (hr : CX_RH) (hm : CX_M149) (ht : A.CX_M149_TRANSFER) :
    URH.Canonical R :=
  native_of_83 red an hr (dirichlet_of_machine hm) ht

theorem URH_FROM_M149_87 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R))
    (hr : CX_RH) (hm : CX_M149) (ht : A.Rate87) :
    URH.Canonical R :=
  native_of_87 red an hr (dirichlet_of_machine hm) ht

/-- The outstanding assertion for the given test family. -/
def WX01 (T : Tests D I) : Prop := CX_RH → CX_M149 → T.CX_M149_TRANSFER

theorem wx01_iff_rate (an : A.Analysis (ofRegistry R))
    (recov : A.Recovery (ofRegistry R)) :
    WX01 A ↔ (CX_RH → CX_M149 → A.Rate87) :=
  ⟨fun h hr hm => Tests.rate_of_transfer (h hr hm),
    fun h hr hm => (Tests.budget_iff_rate an recov).mpr (h hr hm)⟩

end UniversalRHTransfer
end
