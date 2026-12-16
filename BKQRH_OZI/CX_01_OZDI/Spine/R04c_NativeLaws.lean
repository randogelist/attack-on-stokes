import CX_01_OZDI.Spine.R04b_NativeCoordinate

noncomputable section
namespace CX01OZDI

-- Candidate proofs, not elaborated. All laws are conditional on OZDI.
theorem nativeCoordinate_of_rep (h : OZDI.Statement) (i : Index)
    (z : Kodd) (p q : Poly) (hq : evalP q ≠ 0)
    (he : fractionValue p q = (z : ℂ)) :
    (nativeCoordinate i z : ℂ) = fractionPartial i p q := by
  have hz : fractionToNative (fractionPoint p q hq) = z := Subtype.ext he
  rw [← hz, nativeCoordinate_fraction h]

theorem fractionPartial_add (i : Index) (p q r s : Poly)
    (hq : evalP q ≠ 0) (hs : evalP s ≠ 0) :
    fractionPartial i (p*s+r*q) (q*s) =
      fractionPartial i p q + fractionPartial i r s := by
  simp only [fractionPartial, MvPolynomial.pderiv_add, MvPolynomial.pderiv_mul,
    map_add, map_mul]
  field_simp [hq, hs] <;> ring

theorem fractionPartial_mul (i : Index) (p q r s : Poly)
    (hq : evalP q ≠ 0) (hs : evalP s ≠ 0) :
    fractionPartial i (p*r) (q*s) =
      fractionValue p q * fractionPartial i r s +
      fractionValue r s * fractionPartial i p q := by
  simp only [fractionPartial, fractionValue, MvPolynomial.pderiv_mul, map_add, map_mul]
  field_simp [hq, hs] <;> ring

theorem nativeCoordinate_add (h : OZDI.Statement) (i : Index) (a b : Kodd) :
    nativeCoordinate i (a+b) = nativeCoordinate i a + nativeCoordinate i b := by
  obtain ⟨p,q,hq,ha⟩ := native_fraction_exists a
  obtain ⟨r,s,hs,hb⟩ := native_fraction_exists b
  have hqs : evalP (q*s) ≠ 0 := by simpa only [map_mul] using mul_ne_zero hq hs
  have he : fractionValue (p*s+r*q) (q*s) = ((a+b : Kodd) : ℂ) := by
    change fractionValue (p*s+r*q) (q*s) = (a : ℂ)+(b : ℂ)
    rw [← ha, ← hb]
    simp only [fractionValue, map_add, map_mul]
    field_simp [hq, hs] <;> ring
  apply Subtype.ext
  change (nativeCoordinate i (a+b) : ℂ) = (nativeCoordinate i a : ℂ)+(nativeCoordinate i b : ℂ)
  rw [nativeCoordinate_of_rep h i _ _ _ hqs he,
    nativeCoordinate_of_rep h i a p q hq ha,
    nativeCoordinate_of_rep h i b r s hs hb]
  exact fractionPartial_add i p q r s hq hs

theorem nativeCoordinate_mul (h : OZDI.Statement) (i : Index) (a b : Kodd) :
    nativeCoordinate i (a*b) = a * nativeCoordinate i b + b * nativeCoordinate i a := by
  obtain ⟨p,q,hq,ha⟩ := native_fraction_exists a
  obtain ⟨r,s,hs,hb⟩ := native_fraction_exists b
  have hqs : evalP (q*s) ≠ 0 := by simpa only [map_mul] using mul_ne_zero hq hs
  have he : fractionValue (p*r) (q*s) = ((a*b : Kodd) : ℂ) := by
    change fractionValue (p*r) (q*s) = (a : ℂ)*(b : ℂ)
    rw [← ha, ← hb]
    simp only [fractionValue, map_mul]
    field_simp [hq, hs] <;> ring
  apply Subtype.ext
  change (nativeCoordinate i (a*b) : ℂ) = (a : ℂ)*(nativeCoordinate i b : ℂ)+(b : ℂ)*(nativeCoordinate i a : ℂ)
  rw [nativeCoordinate_of_rep h i _ _ _ hqs he,
    nativeCoordinate_of_rep h i a p q hq ha,
    nativeCoordinate_of_rep h i b r s hs hb, ← ha, ← hb]
  exact fractionPartial_mul i p q r s hq hs

theorem nativeCoordinate_rat (h : OZDI.Statement) (i : Index) (r : ℚ) :
    nativeCoordinate i (algebraMap ℚ Kodd r) = 0 := by
  have he : nativeEval (MvPolynomial.C r) = algebraMap ℚ Kodd r := by simp [nativeEval]
  rw [← he]
  apply Subtype.ext
  rw [nativeCoordinate_eval h, MvPolynomial.pderiv_C, map_zero]
  rfl

end CX01OZDI
