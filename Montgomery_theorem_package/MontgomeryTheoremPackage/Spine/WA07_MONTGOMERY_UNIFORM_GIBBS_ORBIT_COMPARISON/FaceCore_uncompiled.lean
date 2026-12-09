import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSaturation_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BesselBounds_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Core coordinates for the face pressure: ordinates below the critical tilt.
On this subset lambda*w_gamma is at least order one away from the Fejer edge.
-/
def faceCoreIndex
    (H : ℕ) (i : Fin (positiveFaceWeightedPacket H).n) : Prop :=
  (positiveFaceWeightedPacket H).frequency i ≤ faceTilt H

/-- Reciprocal-zero mass carried by the face core. -/
def faceCoreMass (H : ℕ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if faceCoreIndex H i then
      (positiveFaceWeightedPacket H).weight i
    else 0

/-- Entropy correction from the large-I0 lower bound on the core. -/
def faceCoreEntropy (H : ℕ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if faceCoreIndex H i then
      1 + Real.log
        (1 + faceTilt H * (positiveFaceWeightedPacket H).weight i)
    else 0

/--
Classical zero-count/mass target for the critical face core.

The first line says zeros below T/log T retain the full leading reciprocal
mass. The second says the accumulated Bessel entropy correction is lower
order than lambda*(log T)^2.
-/
def FaceCoreAsymptotics : Prop :=
  (∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      (positiveFaceWeightedPacket H).mass - faceCoreMass H ≤
        ε * (faceLogScale H) ^ 2) ∧
  (∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      faceCoreEntropy H ≤
        ε * faceTilt H * (faceLogScale H) ^ 2)

/--
Finite Bessel positivity target. It is theoremic: the normalized circle
average of exp(z cos theta) is at least one.
-/
def BesselI0AtLeastOne : Prop :=
  ∀ z : ℝ, 1 ≤ modifiedBesselI0 z

/--
Core-restricted Bessel lower bound. Coordinates outside the core are discarded
using I0>=1, avoiding an O(N(T)) constant loss from the Fejer edge.
-/
def FaceCoreBesselLower : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ H : ℕ,
      faceTilt H * faceCoreMass H - C * faceCoreEntropy H ≤
        (positiveFaceRequest 0 H).torusPressure

/--
The theoremic face-saturation route after the core split.
This proposition names the exact finite/classical obligations and does not add
another research root.
-/
def FaceSaturationSupport : Prop :=
  BesselI0AtLeastOne ∧
  LinearBesselLower ∧
  FaceCoreAsymptotics ∧
  FaceCoreBesselLower

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
