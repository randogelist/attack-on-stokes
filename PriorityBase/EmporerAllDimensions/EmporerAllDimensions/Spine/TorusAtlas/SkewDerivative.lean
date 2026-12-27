import EmporerAllDimensions.Spine.TorusAtlas.Field

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Periodic curl symbol 2πi(q,-p), expressed in the selected free coordinate. -/
def skewDerivative (c : Counts) : Modes :=
  fun j => 2 * (Real.pi : ℂ) * Complex.I * baseModes c j / (scale j : ℂ)

theorem skewDerivative_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (skewDerivative c) :=
  realize d hd (skewDerivative c)

#print axioms skewDerivative_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
