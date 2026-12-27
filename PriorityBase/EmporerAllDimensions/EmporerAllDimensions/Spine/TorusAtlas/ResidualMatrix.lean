import EmporerAllDimensions.Spine.TorusAtlas.Field

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Central channel of the finite three-channel iX stencil, with cyclic neighbours. -/
def residualMatrix (c : Counts) : Modes :=
  fun j =>
    let z := baseModes c
    Complex.I * (freq j 1 : ℂ) * z j +
      (z (j + 1) - z (j + 7)) / (2 * (Real.pi : ℂ))

theorem residualMatrix_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (residualMatrix c) :=
  realize d hd (residualMatrix c)

#print axioms residualMatrix_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
