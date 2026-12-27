import EmporerAllDimensions.Spine.TorusAtlas.Field

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Transpose the square using the RapidRows pairing on both axes. -/
def squareShells (c : Counts) : Modes :=
  pairSlots fun n => centered c (Nat.pair n.unpair.2 n.unpair.1)

theorem squareShells_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (squareShells c) :=
  realize d hd (squareShells c)

#print axioms squareShells_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
