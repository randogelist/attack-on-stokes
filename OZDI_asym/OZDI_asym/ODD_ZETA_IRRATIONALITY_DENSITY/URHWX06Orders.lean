import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Euler
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders

/-!
# Selected URH and the finite Euler tests under signed-order detection

The off-line detection branch needs no separate reflection input. It uses
the Grand line law first, then transports the very same point by the
literal Dedekind cover. No arithmetic image is needed for this route.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open GrandReadout TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

/-- Apply the signed-order implication at the marked point. -/
theorem motivic_of_orders (C : DownwardProviders selectedFamilies)
    (grand : ∀ g s, selectedFamilies.grand.nontrivialZero g s → s.re = (1:ℝ)/2)
    (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedFamilies.motivic.marked := by
  intro m
  obtain ⟨A, hm⟩ := orders m
  rcases hm with ⟨right, refl⟩ | off
  · apply refl.iff_no_right.mpr
    intro s hs hp
    obtain ⟨g, hg⟩ := A.grand C hs.1 (right s hs hp)
    exact hp.ne (grand g s hg).symm
  · intro s hs
    by_contra hn
    obtain ⟨g, hg⟩ := A.grand C hs.1 (off s hs hn)
    exact hn (grand g s hg)

/-- The selected predicates are fixed. Every motivic object must be
covered by one of the two WX-05 signed-order cases. -/
theorem selected_urh_iff_order_windows (C : DownwardProviders selectedFamilies)
    (D : ∀ g, Completion (selectedFamilies.grand.nontrivialZero g))
    (E : selectedFamilies.grand.Datum → EulerData)
    (euler : ∀ g, LocalEuler (D g) (E g))
    (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal ↔ ∀ g, WindowTest (E g) := by
  refine (selected_urh_iff_euler_split C D E euler).trans ⟨And.left, ?_⟩
  intro test
  exact ⟨test, motivic_of_orders C ((selected_line_iff_euler_windows D E euler).mpr test) orders⟩

end Secondgen.Admission.OddURH.WX06

end
