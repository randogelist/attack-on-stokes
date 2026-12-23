import RHRed.GIGAGP.M40.Singleton
import RHRed.GIGAGP.M149Proof.Program
import RHRed.GIGAGP.M149Proof.Higher
import RHRed.GIGAGP.M149Proof.SmallMargins
import RHRedWeakPNT.M149.GammaLower
import RHRedWeakPNT.M149.ZetaSlope
import RHRedWeakPNT.M149.EulerSlope

/-!
Direct forward reduction for the 40-state finite-input machine.
Only the weighted prime products and the analytic estimates are reused.
There is no simulation of a second machine and no parity restriction.
-/
set_option autoImplicit false
namespace GPArithmetic.M40
open GPArithmetic.M149

def testInput (q n : ℕ) : Config := singleInput (2 ^ A q n) (B q n)

/-- An external supplier gives a fresh tape for each pair. -/
def AllYes : Prop := ∀ q n : ℕ, 2 ≤ q → Accepts (testInput q n)

theorem accepts_of_giga {a e : ℕ}
    (h : GIGA_GP (2 ^ a) (Finsupp.single 2 e)) : Accepts (singleInput (2 ^ a) e) :=
  accepts_of_le ((single_two_iff a e).mp h)

theorem yes_of_grid (hg : GridFormula) (hf : FiniteComparisons) : AllYes := by
  intro q n hq
  unfold testInput
  apply accepts_of_le
  rcases le_or_gt n q with hn | hn
  · exact comparison_of_le hn
  · exact comparison_of_remaining_bounds hg higherPowerBound hf hq hn

theorem allYes_of_grh_with_finite
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (hf : FiniteComparisons) (grh : DirichletLZerosOnLine) : AllYes :=
  yes_of_grid (gridFormula_of_dirichlet hh ⟨gammaLower, zetaSlope, eulerSlope⟩
    (hp grh) grh) hf

#print axioms accepts_of_le
#print axioms allYes_of_grh_with_finite
end GPArithmetic.M40
