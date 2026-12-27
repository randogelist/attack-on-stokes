import EmporerAllDimensions.Spine.TorusAtlas.Field

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Apply the squared radial weight to the entire complex coefficient. -/
def spectralWeight (c : Counts) : Modes :=
  fun j => (weightSq (freq j) : ℂ) * baseModes c j

theorem spectralWeight_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (spectralWeight c) :=
  realize d hd (spectralWeight c)

#print axioms spectralWeight_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
