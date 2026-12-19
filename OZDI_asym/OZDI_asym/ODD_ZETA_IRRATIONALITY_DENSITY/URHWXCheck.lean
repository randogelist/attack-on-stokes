import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeScope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeLog
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeShared
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGridCheck
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindScope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindGridScope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Check
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03RationalCheck
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Check
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Check
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrand

/-!
# Joint check of the selected URH inputs

Section 41.4 of the DAI conditional closure register, revision 5.
The arithmetic argument in §36.1 must still supply a literal Dedekind
zero at the original point for every right-hand motivic mark.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel

/-- Use one Grand image and one set of radius bounds for both sectors.
The selected realizations, reflection and detection are explicit inputs. -/
theorem selected_urh_shared_grand_image
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (liftL : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      Nonempty (WX01.GammaLift (selectedFamilies.hecke.value L) (G.data g)))
    (E : WX02.EulerRealization selectedFamilies.hecke)
    (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (rhoM : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    (GI : WX06.GrandImage)
    (detect : ∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → 1/2 < s.re →
      ∃ d, (dedekindMarked literalDedekindFamily).nontrivialZero d s) :
    UNIVERSAL_RH selectedUniversal := by
  have hD := WX01.selected_dedekind_cover G liftL (WX02.selected_h2 E)
  have mImageRaw : ∀ m, RightImage (selectedFamilies.motivic.marked.nontrivialZero m)
      GI.model GI.indices := by
    intro m s hs hr
    obtain ⟨d, hd⟩ := detect m s hs hr
    obtain ⟨g, hg⟩ := hD d s hd
    exact GI.image g s hg hr
  exact WX06.selected_urh_with_grand_image
    (WX01.selected_providers G liftL (WX02.selected_h2 E) (WX03.mixedProduct M))
    (fun g => (divisorOfPLSI G g).reflectLeft)
    rhoM GI mImageRaw GI.inputs GI.bounds

/-- Exercise the two WX-05 adapters with the same downward providers.
The signed-order cases are arithmetic input for each selected object. -/
theorem selected_urh_shared_of_order_cases
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (liftL : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      Nonempty (WX01.GammaLift (selectedFamilies.hecke.value L) (G.data g)))
    (E : WX02.EulerRealization selectedFamilies.hecke)
    (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal := by
  let C := WX01.selected_providers G liftL (WX02.selected_h2 E) (WX03.mixedProduct M)
  exact selected_urh_shared_grand_image G liftL E M
    (WX05.selected_reflection_of_orders C (fun g => (divisorOfPLSI G g).reflectLeft)
      GI orders)
    GI (WX05.selected_detection_of_orders orders)

#check selected_urh_shared_grand_image
#print axioms WX01.selected_hecke_cover
#print axioms WX01.selected_log_cover
#print axioms WX01.selected_finite_root
#print axioms WX01.Scope.no_cover
#print axioms WX02.selected_h2
#print axioms WX03.mixedProduct_value
#print axioms GrandReadout.selected_h4
#print axioms WX06.selected_urh_with_grand_image
#print axioms selected_urh_shared_grand_image
#print axioms selected_urh_shared_of_order_cases

end Secondgen.Admission.OddURH

end
