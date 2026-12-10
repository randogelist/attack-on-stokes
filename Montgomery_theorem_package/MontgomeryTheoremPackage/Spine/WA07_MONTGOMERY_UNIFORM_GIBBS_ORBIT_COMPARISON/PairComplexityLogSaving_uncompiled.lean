import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairComplexityPowerSaving_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Logarithmic pair-complexity donor.

The exponent 8 is the exact fixed-power borderline coming from
  square mass V_h << log^2(h)/h
and the fourth-root Dini receiver.  Any positive reserve above eight makes
the dyadic shell contribution summable.
-/
def CriticalHighShellPairComplexityLogSaving : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ∃ W : PairComplexityWitness Y shell,
        W.value ≤
          C * (1 + upperShellHeight Y shell) /
            Real.rpow (upperFourthLogWeight Y shell) (8 + η)

/--
Theoremic asymptotic bridge target.

Using PairComplexityControlsCenteredEnergy and the classical square-mass law,
the shell Dini cost is O(log(h)^(-1-eta/4)); its dyadic sum is a convergent
tail and therefore o((log H)^2).
-/
def PairComplexityLogSavingToExactPairDini : Prop :=
  PairComplexityControlsCenteredEnergy →
  CriticalHighShellSquareMassLaw →
  CriticalHighShellPairComplexityLogSaving →
    CriticalHighShellExactPairDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
