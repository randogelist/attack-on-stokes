import CollatzDeltaOne.PotentialImprovement.Spine.LogDerivativeProduct

namespace CollatzDeltaOne.PotentialImprovement

set_option backward.isDefEq.respectTransparency false in
theorem logDerivativeFive (f1 f2 f3 f4 f5 : ℝ → ℝ)
    (k a1 a2 a3 a4 a5 : ℝ)
    (h1 : HasDerivAt f1 (a1*f1 k) k)
    (h2 : HasDerivAt f2 (a2*f2 k) k)
    (h3 : HasDerivAt f3 (a3*f3 k) k)
    (h4 : HasDerivAt f4 (a4*f4 k) k)
    (h5 : HasDerivAt f5 (a5*f5 k) k) :
    HasDerivAt (fun x => f1 x*f2 x*f3 x*f4 x*f5 x)
      ((a1+a2+a3+a4+a5)*(f1 k*f2 k*f3 k*f4 k*f5 k)) k := by
  have h12 := logDerivativeMul f1 f2 k a1 a2 h1 h2
  have h123 := logDerivativeMul (fun x => f1 x*f2 x) f3 k (a1+a2) a3 h12 h3
  have h1234 := logDerivativeMul (fun x => f1 x*f2 x*f3 x) f4 k (a1+a2+a3) a4 h123 h4
  exact logDerivativeMul (fun x => f1 x*f2 x*f3 x*f4 x) f5 k (a1+a2+a3+a4) a5 h1234 h5

end CollatzDeltaOne.PotentialImprovement
