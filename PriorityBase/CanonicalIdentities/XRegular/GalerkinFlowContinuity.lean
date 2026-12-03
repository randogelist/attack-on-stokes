import XRegular.GalerkinFlowMeasurability
import XRegular.GalerkinMeasurableData

/-! Joint continuity of the native finite coefficient trajectory and quartic action density. -/

open MethbokeAddon.EhrenfestObstruction SingularClosure
open scoped ENNReal NNReal

namespace AttackOnStokes.XRegular

variable {P : Type*} [TopologicalSpace P]

/-- At the physical cutoff `n + 1`, joint continuity requires only continuous dependence
of the finitely many projected initial coefficients on the datum. -/
theorem continuous_canonicalFiniteState (ν : ℝ) (hν : 0 < ν) (a : P → SmoothDatum) (n : ℕ)
    (hi : Continuous (fun p =>
      restrictFiniteState (n + 1) ((canonicalFamily ν hν (a p) n).coeff 0))) :
    Continuous (fun q : P × ℝ≥0 =>
      restrictFiniteState (n + 1) ((canonicalFamily ν hν (a q.1) n).coeff (q.2 : ℝ))) :=
  continuous_galerkinState_joint hν.le (fun p => canonicalFamily ν hν (a p) n) hi

/-- This is the real-valued integrand before conversion to a nonnegative extended real. -/
theorem continuous_torusDensityReal_nonneg (ν : ℝ) (hν : 0 < ν) (a : P → SmoothDatum)
    (ha : Continuous (fun q : P × Vec => (a q.1).val q.2)) (n : ℕ) :
    Continuous (fun q : P × ℝ≥0 => canonicalD ν hν (a q.1) n (q.2 : ℝ) ^ 2 / ν ^ 3) := by
  have hs := continuous_canonicalFiniteState ν hν a n
    (continuous_restrictFiniteState_initial ν hν a ha n)
  have hD : Continuous (fun q : P × ℝ≥0 => canonicalD ν hν (a q.1) n (q.2 : ℝ)) := by
    unfold canonicalD coefficientDissipation
    apply continuous_finsetSum
    intro k hk
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (Complex.continuous_normSq.comp
      ((continuous_apply i).comp ((continuous_apply (⟨k, hk⟩ : ↥(cutoffModes (n + 1)))).comp hs)))
  exact (hD.pow 2).div_const _

/-- Joint continuity of the ordinary native Galerkin quartic density on forward time. -/
theorem continuous_torusDensity_nonneg (ν : ℝ) (hν : 0 < ν) (a : P → SmoothDatum)
    (ha : Continuous (fun q : P × Vec => (a q.1).val q.2)) (n : ℕ) :
    Continuous (fun q : P × ℝ≥0 => torusDensity ν hν (a q.1) n (q.2 : ℝ)) :=
  ENNReal.continuous_ofReal.comp (continuous_torusDensityReal_nonneg ν hν a ha n)

#print axioms continuous_canonicalFiniteState
#print axioms continuous_torusDensityReal_nonneg
#print axioms continuous_torusDensity_nonneg

end AttackOnStokes.XRegular
