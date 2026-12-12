import KTheta6N.Spine.KTHETA_SMALL_PRIME_STEP4
import KTheta6N.Spine.FRowFactorial
import KTheta6N.Spine.FMiddle
import KTheta6N.Spine.FHigh
import KTheta6N.Spine.FTail
import KTheta6N.Spine.FRate
import KTheta6N.Spine.FArch

/- Candidate endpoint. Its proof and all its dependencies still need an
external Lean kernel build and theorem-level axiom audit. -/
open Filter
namespace KTheta.Frontier
noncomputable section

theorem remainingRowFactorial (n : ℕ) : SmallStep4.RemainingRowFactorial n := by
  intro a ha i hi hia
  exact Row.rowFactorialForm i.val a hi hia

theorem frozenSmall : CustomSmall.FrozenSmallCoefficientBound := by
  apply SmallStep4.frozenSmall_of_rowFactorial
  exact Filter.Eventually.of_forall remainingRowFactorial

theorem irrational_of_five_inputs
    (hmiddle : CustomChain.MiddleCoefficients)
    (hhigh : CustomChain.HighCoefficients)
    (htail : CustomChain.TailCoefficients)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  Phase9.Comparison.irrational_of_six_inputs
    frozenSmall hmiddle hhigh htail hconfig hmiddleRate

end
end KTheta.Frontier
