import EmporerAllDimensions.Spine.TorusAtlas.Field

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Trace of three channels at residual coordinate zero, using cyclic neighbours. -/
def aliasedTrace (c : Counts) : Modes :=
  fun j =>
    let z := baseModes c
    z j + (z (j + 7) + z (j + 1)) / 2

theorem aliasedTrace_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (aliasedTrace c) :=
  realize d hd (aliasedTrace c)

#print axioms aliasedTrace_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
