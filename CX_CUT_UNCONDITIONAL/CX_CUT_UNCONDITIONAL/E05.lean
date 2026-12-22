import CX_CUT_UNCONDITIONAL
import CX_CUT_Registry

/-! E05 only. The statement below is the fifth conjunct of the frozen target. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment

theorem CX_CUT_E05 (S T : Registry) (m : ℕ) (hm : m < 290 ∨ m % 2 = 1) :
    total (cut (UniversalRows S)) m = total (cut (UniversalRows T)) m :=
  registryTotal_eq S T m hm

end CutConstruction
end
