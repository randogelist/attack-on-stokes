import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGridJoint
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGridScope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeShared
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandDivisor
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Trace
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders

/-!
# BX-15 at the selected image root

Use a single Grand realization for the grid and for reflection. Both
applications still need the grid supplier, the finite Hecke products,
the Grand image estimates and the indicated motivic data.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel

/-- BX-16 implies the simultaneous BX-15 tests for any admissible readings.
The additional product estimates enter only through the second cover. -/
theorem selected_joint_of_finite
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (S : SampledLifts selectedFamilies.hecke selectedFamilies.grand G) (hp : S.Products)
    (d : GridSamples trivialHeckeSector) (a : GridSamples selectedFamilies.hecke)
    (b : GridSamples (grandGridFamily G)) : JointGrids d a b :=
  (selected_joint_iff (GrandValues.ofAdapter (F := selectedFamilies.grand) G) d a b).mpr
    ⟨selected_finite_cover G S, S.hecke_of_products hp⟩

/-- The normalized functions from WX-04 already suffice for the targets. -/
def GrandValues.ofCompletion {F : LanglandsFamily}
    (D : ∀ g, GrandReadout.Completion (F.nontrivialZero g)) : GrandValues F where
  W := fun g => (D g).H
  entire := fun g => (D g).entire
  nonzero := fun g => ⟨5/2, (D g).anchor_ne⟩
  marks := fun g s _ => (D g).marks s

/-- Section 41.4 with (34.2) for both covers. Detection preserves the
original point through both steps, so the very same Grand image works. -/
theorem selected_joint_image
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    {d : GridSamples trivialHeckeSector} {a : GridSamples selectedFamilies.hecke}
    {b : GridSamples (grandGridFamily G)} (h : JointGrids d a b)
    (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (rhoM : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    (GI : WX06.GrandImage)
    (detect : ∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → 1/2 < s.re →
      ∃ x, (dedekindMarked literalDedekindFamily).nontrivialZero x s) :
    UNIVERSAL_RH selectedUniversal := by
  let C := selected_joint_providers (GrandValues.ofAdapter (F := selectedFamilies.grand) G)
    h (WX03.mixedProduct M)
  have hD := C.dedekind.trans C.hecke
  have hm : ∀ m, RightImage (selectedFamilies.motivic.marked.nontrivialZero m)
      GI.model GI.indices := by
    intro m s hs hr
    obtain ⟨x, hx⟩ := detect m s hs hr
    obtain ⟨g, hg⟩ := hD x s hx
    exact GI.image g s hg hr
  exact WX06.selected_urh_with_grand_image (T := GI.model) (J := GI.indices)
    C (fun g => (divisorOfPLSI G g).reflectLeft) rhoM GI hm GI.inputs GI.bounds

/-- Alternatively use the functional equations of the WX-04 completions
for Grand reflection and the WX-05 signed orders for motivic detection. -/
theorem selected_joint_orders
    (D : ∀ g, GrandReadout.Completion (selectedFamilies.grand.nontrivialZero g))
    {d : GridSamples trivialHeckeSector} {a : GridSamples selectedFamilies.hecke}
    {b : GridSamples (GrandValues.ofCompletion (F := selectedFamilies.grand) D).family}
    (h : JointGrids d a b) (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders
    (selected_joint_providers (GrandValues.ofCompletion (F := selectedFamilies.grand) D)
      h (WX03.mixedProduct M))
    (fun g => (D g).fe.reflectLeft (D g).marks) GI orders

#check @selected_grid_cover
#check @selected_approx_cover
#check @selected_joint_iff
#print axioms selected_joint_of_finite
#print axioms GrandValues.ofCompletion
#print axioms selected_joint_image
#print axioms selected_joint_orders

end Secondgen.Admission.OddURH.WX01

end
