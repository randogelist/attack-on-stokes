import EmporerAllDimensions.Spine.TorusAtlas.Field

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Finite row part of RapidAbsorption with the even-column projection. -/
def rowShift (c : Counts) : Modes :=
  pairSlots fun n =>
    let i := n.unpair.1
    let j := n.unpair.2
    centered c (Nat.pair (if j % 2 = 0 then i + 1 else i) j)

theorem rowShift_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (rowShift c) :=
  realize d hd (rowShift c)

#print axioms rowShift_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
