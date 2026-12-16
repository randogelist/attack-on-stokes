import CX_01_OZDI.Spine.R01_TransportLeibniz

noncomputable section
namespace CX01OZDI

-- Generic quotient compatibility, independent of zeta and admission.
theorem quotient_rule_compatible (a b c d da db dc dd : ℂ)
    (hb : b ≠ 0) (hd : d ≠ 0)
    (he : a*d = b*c)
    (hde : da*d + a*dd = db*c + b*dc) :
    (b*da-a*db)/b^2 = (d*dc-c*dd)/d^2 := by
  have ha : a = b*c/d := (eq_div_iff hd).2 he
  have hda : da = (db*c+b*dc-a*dd)/d := by
    apply (eq_div_iff hd).2
    linear_combination hde
  rw [hda, ha]
  field_simp [hb, hd]
  <;> ring

-- Fractions of polynomial evaluations; denominator nonvanishing is explicit.
def fractionValue (p q : Poly) : ℂ := evalP p / evalP q

def fractionPartial (i : Index) (p q : Poly) : ℂ :=
  (evalP q * evalP (MvPolynomial.pderiv i p) -
    evalP p * evalP (MvPolynomial.pderiv i q)) / (evalP q)^2

theorem fractionPartial_wellDefined (h : OZDI.Statement) (i : Index)
    (p q r s : Poly) (hq : evalP q ≠ 0) (hs : evalP s ≠ 0)
    (he : fractionValue p q = fractionValue r s) :
    fractionPartial i p q = fractionPartial i r s := by
  have hc : evalP p * evalP s = evalP q * evalP r := by
    have hh := (div_eq_div_iff hq hs).mp he
    simpa [mul_comm] using hh
  have hp : p*s = q*r := evalP_injective h (by simpa only [map_mul] using hc)
  have hdp := congrArg (fun t : Poly => evalP (MvPolynomial.pderiv i t)) hp
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_add,
    map_mul, map_mul, map_mul, map_mul] at hdp
  unfold fractionPartial
  apply quotient_rule_compatible _ _ _ _ _ _ _ _ hq hs hc
  linear_combination hdp

end CX01OZDI
