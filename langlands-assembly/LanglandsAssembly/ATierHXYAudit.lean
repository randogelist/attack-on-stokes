import LanglandsAssembly.ATierHXY

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace ATierHXY

/-- The universal fixed-pair equivalence is available through the exact adapter. -/
example (X Y : ℕ) : HXY X Y ↔ _root_.RiemannHypothesis :=
  HXY_iff_nativeRH X Y

/-- `H00` is not a separate input: it is definitionally the `(0,0)` case. -/
example : H00 = HXY 0 0 := rfl

example : H00 ↔ _root_.RiemannHypothesis :=
  H00_iff_nativeRH

example (X Y : ℕ) :
    (HXY X Y ↔ BanachExt) ∧
    (HXY X Y ↔ HilbertRep) ∧
    (HXY X Y ↔ HolExt) :=
  ⟨HXY_iff_banachExt X Y, HXY_iff_hilbertRep X Y,
    HXY_iff_holExt X Y⟩

/-- Keep the external source theorem dependency visible in native output. -/
#print axioms LanglandsAssembly.ATierHXY.HXY_THREE_FUNCTION_SPACE_EQUIVALENCES
#print axioms LanglandsAssembly.ATierHXY.H00_iff_nativeRH
#print axioms LanglandsAssembly.ATierHXY.HXY_iff_banachExt
#print axioms LanglandsAssembly.ATierHXY.HXY_iff_hilbertRep
#print axioms LanglandsAssembly.ATierHXY.HXY_iff_holExt

end ATierHXY
end LanglandsAssembly
