import Spine.BondSiegelRationalAnalyticBranch
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

namespace IsingMatching

theorem BOND_COMPLEX_LOCAL_INVERSE_GERM
    (F : ℂ → ℂ) (v : ℂ)
    (hf : AnalyticAt ℂ F v) (hd : deriv F v ≠ 0) :
    AnalyticAt ℂ (hf.hasStrictDerivAt.localInverse _ _ _ hd) (F v) := by
  exact hf.analyticAt_localInverse hd

end IsingMatching
