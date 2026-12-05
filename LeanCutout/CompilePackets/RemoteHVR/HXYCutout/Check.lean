import HXYThreeSpaces.HXY

set_option autoImplicit false
noncomputable section

namespace HXYCutout

#check (HXYThreeSpaces.HXY_iff_nativeRH :
  ∀ X Y : ℕ, HXYThreeSpaces.HXY X Y ↔ _root_.RiemannHypothesis)

/-- The former H00 endpoint is exactly the `(0,0)` specialization. -/
theorem H00_iff_nativeRH :
    HXYThreeSpaces.HXY 0 0 ↔ _root_.RiemannHypothesis :=
  HXYThreeSpaces.HXY_iff_nativeRH 0 0

#print axioms HXYThreeSpaces.nativeRH_of_HXY
#print axioms HXYThreeSpaces.HXY_of_nativeRH
#print axioms HXYThreeSpaces.HXY_iff_nativeRH
#print axioms HXYCutout.H00_iff_nativeRH

end HXYCutout
