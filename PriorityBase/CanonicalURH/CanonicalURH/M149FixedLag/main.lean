import CanonicalURH.M149Transfer.main
import CanonicalURH.M149FixedLag.Spine.LagRegistry

/-! Native receiver for the fixed-lag and determinant presentations.
The literal machine adapter is in UniversalRH_FixedLag. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer.FixedLag
variable {D I Row : Type*} {R : URH.Registry D} {F : Family D I Row}

theorem native_of_det617
    (red : F.tables.toTests.RegistryReduction (ofRegistry R))
    (an : F.tables.toTests.Analysis176 (ofRegistry R))
    (rows : F.Rows) (lo : F.LowerData (ofRegistry R))
    (hr : CX_RH) (hm : DirichletLine) (ht : F.Determinants) :
    URH.Canonical R :=
  (native_iff R).mp (F.canonical_det red an rows lo hr hm ht)

theorem native_of_fixed621
    (red : F.tables.toTests.RegistryReduction (ofRegistry R))
    (an : F.tables.toTests.Analysis176 (ofRegistry R))
    (rows : F.Rows) (lo : F.LowerData (ofRegistry R)) (hf : F.Filters)
    (hr : CX_RH) (hm : DirichletLine) (ht : F.FixedLags) :
    URH.Canonical R :=
  (native_iff R).mp (F.canonical_fixed red an rows lo hf hr hm ht)

end UniversalRHTransfer.FixedLag
end
