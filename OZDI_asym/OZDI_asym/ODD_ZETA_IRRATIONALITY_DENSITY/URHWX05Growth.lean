import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Products
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Cauchy

/-!
# WX-05. Readouts from the arithmetic matches and an upper growth bound

The two limits are derived independently for one and the same marked
object. The full and arithmetic readings do not depend on the choice
of valid models. Finite prime statistics can still differ.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

variable {H : StripLFamily} {m : H.Object}

def Realization.ofGrowth (C : Completion H m) (A : EulerMatch H m)
    (h : C.CircleGrowth) : Realization H m :=
  ⟨C, A, C.diskLimit_of_growth h⟩

structure GrowthData (H : StripLFamily) (m : H.Object) where
  completed : Completion H m
  arithmetic : EulerMatch H m
  growth : completed.CircleGrowth

def GrowthData.realization (W : GrowthData H m) : Realization H m :=
  Realization.ofGrowth W.completed W.arithmetic W.growth

def ResidualGrowth :=
  ∀ m : Motivic.Object, Nonempty (Mark Motivic m) → GrowthData Motivic m

def supplyOfGrowth (G : ResidualGrowth) : ResidualModels :=
  supplyOfEuler (fun m h => (G m h).realization)

def selected_readout_of_growth (G : ResidualGrowth) :
    ∀ m, AxisReadout (Motivic.marked.nontrivialZero m) (bM m)
      (fM (supplyOfGrowth G) m) (aM (supplyOfGrowth G) m) :=
  selected_motivic_readout (supplyOfGrowth G)

theorem Model.full_eq (M N : Model H m) : M.completed.full = N.completed.full :=
  funext (M.completed.full_unique N.completed M.disks N.disks)

theorem Model.arithmetic_eq (M N : Model H m) :
    reading M.arithmetic.data.statistic = reading N.arithmetic.data.statistic := by
  have he : innerReading M.arithmetic.data.statistic = innerReading N.arithmetic.data.statistic := by
    funext j k
    exact (M.recovery j k).limUnder_eq.trans (N.recovery j k).limUnder_eq.symm
  funext j
  unfold reading
  rw [he]

theorem selected_readings_eq (S T : ResidualModels) :
    fM S = fM T ∧ aM S = aM T :=
  ⟨funext (fun m => (extendModels S m).full_eq (extendModels T m)),
    funext (fun m => (extendModels S m).arithmetic_eq (extendModels T m))⟩

/-- Only independence of the choice of model. The sparse estimate remains open. -/
theorem selected_h7_iff (S T : ResidualModels) :
    (∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM S m j - aM S m j) ≤ 1) ↔
    (∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM T m j - aM T m j) ≤ 1) := by
  rw [(selected_readings_eq S T).1, (selected_readings_eq S T).2]

end Secondgen.Admission.OddURH.WX05

end
