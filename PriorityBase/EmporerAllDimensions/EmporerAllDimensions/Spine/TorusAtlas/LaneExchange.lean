import EmporerAllDimensions.Spine.TorusAtlas.Field

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Four lanes read consecutively by the RapidProduct interleaving rule. -/
def laneExchange (c : Counts) : Modes :=
  pairSlots fun n => centered c (4 * (n % 4) + n / 4)

theorem laneExchange_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (laneExchange c) :=
  realize d hd (laneExchange c)

#print axioms laneExchange_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
