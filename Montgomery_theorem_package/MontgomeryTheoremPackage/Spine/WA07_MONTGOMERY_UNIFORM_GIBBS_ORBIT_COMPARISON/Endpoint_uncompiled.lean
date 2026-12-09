import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.Definitions_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Exact WA07 endpoint.  This is definitionally the uniform pressure comparison;
there is no opaque `supply : target` field.
-/
abbrev Holds (F : MontgomeryCriticalFamily) : Prop :=
  UniformGibbsOrbitComparison F

theorem holds_iff_uniformComparison (F : MontgomeryCriticalFamily) :
    Holds F ↔ UniformGibbsOrbitComparison F :=
  Iff.rfl

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
