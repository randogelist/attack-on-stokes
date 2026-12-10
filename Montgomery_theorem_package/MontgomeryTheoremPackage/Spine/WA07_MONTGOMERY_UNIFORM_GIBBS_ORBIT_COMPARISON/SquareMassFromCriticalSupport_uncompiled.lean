import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ZeroCountSquareMass_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Compatibility adapter for the corrected multiplicity-aware square-mass port.
-/
theorem criticalZeroSupport_to_highShellSquareMass
    (hPort : CriticalZeroSupportToHighShellSquareMass)
    (Z : CriticalZeroCountSupport) :
    CriticalHighShellSquareMassLaw :=
  hPort Z

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
