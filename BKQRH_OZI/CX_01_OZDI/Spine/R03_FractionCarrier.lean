import CX_01_OZDI.Spine.R02_FractionTransport

noncomputable section
namespace CX01OZDI

-- Explicit fraction carrier, before identifying it with IntermediateField.adjoin.
def FractionCarrier := {z : ℂ // ∃ p q : Poly, evalP q ≠ 0 ∧ fractionValue p q = z}

def fractionPoint (p q : Poly) (hq : evalP q ≠ 0) : FractionCarrier :=
  ⟨fractionValue p q, p, q, hq, rfl⟩

-- Choice is harmless by R33 representation independence.
def fractionCoordinate (i : Index) (v : FractionCarrier) : ℂ :=
  fractionPartial i (Classical.choose v.property)
    (Classical.choose (Classical.choose_spec v.property))

theorem fractionCoordinate_eval (h : OZDI.Statement) (i : Index)
    (p q : Poly) (hq : evalP q ≠ 0) :
    fractionCoordinate i (fractionPoint p q hq) = fractionPartial i p q := by
  unfold fractionCoordinate
  apply fractionPartial_wellDefined h i _ _ p q
  · exact (Classical.choose_spec (Classical.choose_spec (fractionPoint p q hq).property)).1
  · exact hq
  · exact (Classical.choose_spec (Classical.choose_spec (fractionPoint p q hq).property)).2

theorem fractionPartial_as_fraction (i : Index) (p q : Poly)
    (hq : evalP q ≠ 0) :
    ∃ r s : Poly, evalP s ≠ 0 ∧ fractionValue r s = fractionPartial i p q := by
  refine ⟨q * MvPolynomial.pderiv i p - p * MvPolynomial.pderiv i q, q^2, ?_, ?_⟩
  · simpa only [map_pow] using pow_ne_zero 2 hq
  · simp only [fractionValue, fractionPartial, map_sub, map_mul, map_pow]

def fractionCoordinateSelf (i : Index) (v : FractionCarrier) : FractionCarrier := by
  refine ⟨fractionCoordinate i v, ?_⟩
  exact fractionPartial_as_fraction i _ _
    (Classical.choose_spec (Classical.choose_spec v.property)).1

end CX01OZDI
