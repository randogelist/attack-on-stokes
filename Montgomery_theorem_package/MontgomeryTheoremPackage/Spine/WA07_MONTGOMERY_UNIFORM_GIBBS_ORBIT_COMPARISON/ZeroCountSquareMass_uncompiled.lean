import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthCorrelation_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BandlimitedWavelet_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ClassicalZeroCountPort_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Multiplicity-aware classical square-mass port.

The actual fixed-fourth packet is indexed by DISTINCT zero ordinates and its
coefficient at gamma contains analytic multiplicity m_gamma.  Therefore the
correct square mass is

  sum_gamma m_gamma^2 * |baseCoefficient(gamma)|^2.

A distinct-zero count times an O(1/h)^2 base bound is not sufficient.

The classical unit-shell estimate

  sum_{gamma in (u,u+1]} m_gamma = O(log u)

implies

  sum_{gamma in (u,u+1]} m_gamma^2
    <= (sum m_gamma)^2
    = O(log^2 u).

Combining this with quadratic vanishing below h and reciprocal O(1/gamma)
decay on h<gamma<=2h gives

  squareMass << log^2(2h)/h.

This is classical/theorem-port support, not a Montgomery research input.
-/
def CriticalZeroSupportToHighShellSquareMass : Prop :=
  ∀ Z : CriticalZeroCountSupport,
    CriticalHighShellSquareMassLaw

/--
Base-factor coefficient bound retained from the explicit spline profile.
This statement deliberately excludes analytic multiplicity.
-/
def CriticalHighShellBaseCoefficientBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ Y shell : ℕ,
      N ≤ Y →
      upperFourthActive Y shell →
      ∀ γ : ℝ,
        0 < γ →
        γ ≤ 2 * upperShellHeight Y shell →
        |upperFourthWaveletBaseCoefficient Y shell γ| ≤
          C / (1 + upperShellHeight Y shell)

theorem criticalHighShellBaseCoefficientBound :
    CriticalHighShellBaseCoefficientBound := by
  refine ⟨20, by norm_num, 1, ?_⟩
  intro Y shell hY _hActive γ hγ hγ2
  exact upperFourthWaveletBaseCoefficient_abs_le
    Y shell hY hγ hγ2

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
