import QQRHCompact

/- Check both the global Mathlib predicate and its explicit statement. -/
#print RiemannHypothesis
#print QQRHPrimeRootArithmetic.Compact.partAB
#check @QQRHPrimeRootArithmetic.Compact.reflectCap
#check @QQRHGrid.cap

namespace QQRHInspection

theorem extracted :
    ∀ (s : ℂ) (_ : riemannZeta s = 0)
      (_ : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2 :=
  QQRHPrimeRootArithmetic.Compact.partAB

theorem direct : _root_.RiemannHypothesis :=
  QQRHPrimeRootArithmetic.Compact.reflectCap

theorem bound :
    ∀ {T X : ℝ}, 4 ≤ X → ∀ {z : ℂ}, z ∈ RHRed.Box.zeros T →
      X ^ z.re ≤ 2 * Real.sqrt X :=
  @QQRHGrid.cap

end QQRHInspection

#print axioms QQRHGrid.cap
#print axioms QQRHPrimeRootArithmetic.Compact.reflectCap
#print axioms QQRHPrimeRootArithmetic.Compact.partAB
#print axioms QQRHInspection.extracted
