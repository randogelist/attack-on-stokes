import CX_01_OZDI.Spine.R00_FaithfulEvaluation

noncomputable section
namespace CX01OZDI

-- Prefer operations defined through the unique representative: their
-- evaluation identities follow immediately from the algebra homomorphism.
def transportedAdd (h : OZDI.Statement) (a b : EvalImage) : EvalImage :=
  evalImageMap ((evalImageEquiv h).symm a + (evalImageEquiv h).symm b)

def transportedMul (h : OZDI.Statement) (a b : EvalImage) : EvalImage :=
  evalImageMap ((evalImageEquiv h).symm a * (evalImageEquiv h).symm b)

theorem transportedPartial_add_eval (h : OZDI.Statement) (i : Index) (p q : Poly) :
    (transportedPartial h i (evalImageMap (p + q))).val =
      (transportedPartial h i (evalImageMap p)).val +
      (transportedPartial h i (evalImageMap q)).val := by
  rw [transportedPartial_eval, transportedPartial_eval, transportedPartial_eval]
  change evalP (MvPolynomial.pderiv i (p + q)) = _
  simp only [evalImageMap, map_add]

theorem transportedPartial_mul_eval (h : OZDI.Statement) (i : Index) (p q : Poly) :
    (transportedPartial h i (evalImageMap (p * q))).val =
      evalP p * (transportedPartial h i (evalImageMap q)).val +
      evalP q * (transportedPartial h i (evalImageMap p)).val := by
  rw [transportedPartial_eval, transportedPartial_eval, transportedPartial_eval]
  change evalP (MvPolynomial.pderiv i (p * q)) = _
  simp only [evalImageMap, MvPolynomial.pderiv_mul, map_add, map_mul]
  ring

theorem transportedPartial_const (h : OZDI.Statement) (i : Index) (q : ℚ) :
    (transportedPartial h i (evalImageMap (MvPolynomial.C q))).val = 0 := by
  rw [transportedPartial_eval]
  change evalP (MvPolynomial.pderiv i (MvPolynomial.C q)) = 0
  rw [MvPolynomial.pderiv_C, map_zero]

end CX01OZDI
