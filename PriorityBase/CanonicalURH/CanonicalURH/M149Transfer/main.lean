import CanonicalURH.M149Transfer.Spine.Native
import CanonicalURH.M149Transfer.Spine.Majority
import CanonicalURH.M149Transfer.Spine.Checks

/-! Native receiver. The separate join module attaches the literal machine.
Every analytic and registry dependency is an explicit argument. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer
variable {D I : Type*} {R : URH.Registry D} {A : Tests D I}

theorem native_of_projected (hr : CX_RH) (hm : DirichletLine)
    (ht : (ofRegistry R).Projected) : URH.Canonical R :=
  (native_iff R).mp (Germs.of_projected hr hm ht)

theorem native_of_87 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R)) (hr : CX_RH) (hm : DirichletLine)
    (ht : A.Rate87) : URH.Canonical R :=
  (native_iff R).mp (Tests.canonical_of_rate red an hr hm ht)

theorem native_of_83 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R)) (hr : CX_RH) (hm : DirichletLine)
    (ht : A.CX_M149_TRANSFER) : URH.Canonical R :=
  (native_iff R).mp (Tests.canonical_of_budget red an hr hm ht)

theorem native_iff_83 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R)) (recov : A.Recovery (ofRegistry R))
    (hr : CX_RH) (hm : DirichletLine) :
    URH.Canonical R ↔ A.CX_M149_TRANSFER :=
  ⟨fun h => Tests.budget_of_canonical recov ((native_iff R).mpr h),
    native_of_83 red an hr hm⟩

end UniversalRHTransfer
end
