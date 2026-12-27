import EmporerAllDimensions.Spine.TorusAtlas.Field

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- BX02 radial multiplier W⁻⁴ with W² = weightSq. -/
def radialDecay (c : Counts) : Modes :=
  fun j => baseModes c j / ((weightSq (freq j) : ℂ) ^ 2)

theorem radialDecay_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (radialDecay c) :=
  realize d hd (radialDecay c)

#print axioms radialDecay_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
