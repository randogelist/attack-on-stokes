import CanonicalURH.M149FixedLag.main
import UniversalRH_M149

/-! Native join. CX_M149 and the r6 rational receiver are imported unchanged. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer.FixedLag
variable {D I Row : Type*} {R : URH.Registry D} {F : Family D I Row}

/-- The one arithmetic condition contains both the cuspidal rows and the D4 tails. -/
def CX_M149_TRANSFER (A : Family D I Row) : Prop := A.Determinants

def WX01 (A : Family D I Row) : Prop :=
  CX_RH → CX_M149 → CX_M149_TRANSFER A

theorem URH_FROM_M149_DETERMINANT
    (red : F.tables.toTests.RegistryReduction (ofRegistry R))
    (an : F.tables.toTests.Analysis176 (ofRegistry R))
    (rows : F.Rows) (lo : CX_RH → CX_M149 → F.LowerData (ofRegistry R))
    (hr : CX_RH) (hm : CX_M149) (ht : CX_M149_TRANSFER F) :
    URH.Canonical R :=
  native_of_det617 (F := F) red an rows (lo hr hm) hr (dirichlet_of_machine hm) ht

theorem URH_FROM_M149_FIXED_LAG
    (red : F.tables.toTests.RegistryReduction (ofRegistry R))
    (an : F.tables.toTests.Analysis176 (ofRegistry R))
    (rows : F.Rows) (lo : CX_RH → CX_M149 → F.LowerData (ofRegistry R))
    (hf : F.Filters) (hr : CX_RH) (hm : CX_M149) (ht : F.FixedLags) :
    URH.Canonical R :=
  native_of_fixed621 (F := F) red an rows (lo hr hm) hf hr (dirichlet_of_machine hm) ht

theorem wx01_iff_r3
    (red : F.tables.toTests.RegistryReduction (ofRegistry R))
    (an : F.tables.toTests.Analysis176 (ofRegistry R))
    (recov : F.tables.toTests.ClearingRecovery176 (ofRegistry R))
    (rows : F.Rows) (he : CX_RH → CX_M149 → F.Estimates (ofRegistry R)) :
    WX01 F ↔ R3.WX01 F.tables := by
  have cmp (hr : CX_RH) (hm : CX_M149) :=
    F.det_iff_r3 red an recov rows (he hr hm) hr (dirichlet_of_machine hm)
  exact ⟨fun h hr hm => (cmp hr hm).mp (h hr hm),
         fun h hr hm => (cmp hr hm).mpr (h hr hm)⟩

theorem wx01_iff_fixed
    (he : CX_RH → CX_M149 → F.Estimates (ofRegistry R)) (hf : F.Filters) :
    WX01 F ↔ (CX_RH → CX_M149 → F.FixedLags) :=
  ⟨fun h hr hm => (F.det_iff_fixed (he hr hm) hf).mp (h hr hm),
   fun h hr hm => (F.det_iff_fixed (he hr hm) hf).mpr (h hr hm)⟩

end UniversalRHTransfer.FixedLag
end
