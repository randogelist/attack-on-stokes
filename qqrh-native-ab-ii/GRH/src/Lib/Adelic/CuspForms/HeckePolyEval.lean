import Lib.Weil.Unramified.SphericalHecke

-- Module overview moved to GRH/Guide/Lib.Adelic.md under Lib.Adelic.CuspForms.HeckePolyEval.

lemma eval_heckePoly {E n} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) t {x} (h :
  x ≠ 0) : (heckePoly w.q (Fintype.card n) t).eval x = x ^ Fintype.card n * heckePolyEval n w t
  x⁻¹ := by erw [Polynomial.eval_finsetSum, Finset.mul_sum]; congr!; simp_all [pow_sub₀]; ring
