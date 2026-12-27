import EmporerAllDimensions.Spine.TorusAtlas.Field
import EmporerAllDimensions.Spine.MixedCells

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Sample a mixed-cell weight at 3/8 while retaining integer frequencies. -/
def cellShift (c : Counts) : Modes :=
  fun j =>
    let w := MixedCells.cellWeightSq (b := 1) 1 (freq j) (fun _ => 3 / 8)
    (w : ℂ) * baseModes c j

theorem cellShift_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (cellShift c) :=
  realize d hd (cellShift c)

#print axioms cellShift_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
