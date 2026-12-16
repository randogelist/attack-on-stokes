import CX_01_OZDI.Spine.R04a_FractionField

noncomputable section
namespace CX01OZDI

-- Transport the self-valued operator; its laws below require OZDI.
def nativeCoordinate (i : Index) (z : Kodd) : Kodd :=
  nativeFractionEquiv (fractionCoordinateSelf i (nativeFractionEquiv.symm z))

theorem nativeCoordinate_fraction (h : OZDI.Statement) (i : Index)
    (p q : Poly) (hq : evalP q ≠ 0) :
    (nativeCoordinate i (fractionToNative (fractionPoint p q hq)) : ℂ) =
      fractionPartial i p q := by
  change (fractionCoordinateSelf i
    (nativeFractionEquiv.symm (nativeFractionEquiv (fractionPoint p q hq)))).val = _
  rw [Equiv.symm_apply_apply]
  exact fractionCoordinate_eval h i p q hq

theorem nativeCoordinate_eval (h : OZDI.Statement) (i : Index) (p : Poly) :
    (nativeCoordinate i (nativeEval p) : ℂ) = evalP (MvPolynomial.pderiv i p) := by
  have hq : evalP (1 : Poly) ≠ 0 := by simp
  have he : fractionToNative (fractionPoint p 1 hq) = nativeEval p := by
    apply Subtype.ext
    change fractionValue p 1 = (nativeEval p : ℂ)
    rw [nativeEval_coe]
    simp [fractionValue]
  rw [← he, nativeCoordinate_fraction h i p 1 hq]
  simp [fractionPartial]

theorem nativeCoordinate_jet (h : OZDI.Statement) (i j : Index) :
    nativeCoordinate i (nativeJet j) = if i = j then 1 else 0 := by
  classical
  have he : nativeEval (MvPolynomial.X j) = nativeJet j := by simp [nativeEval]
  rw [← he]
  apply Subtype.ext
  rw [nativeCoordinate_eval h]
  by_cases hij : i = j
  · subst j
    simp [MvPolynomial.pderiv_X_self]
  · simp [hij, MvPolynomial.pderiv_X_of_ne hij]

end CX01OZDI
