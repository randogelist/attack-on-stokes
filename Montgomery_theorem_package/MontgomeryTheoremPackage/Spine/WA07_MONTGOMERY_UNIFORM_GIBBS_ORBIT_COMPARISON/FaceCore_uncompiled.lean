import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSaturation_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BesselLowerSmallArc_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
A thinner Bessel core.  The cutoff

  U_T = T/(1+|log T|)^3

still has log U_T / log T -> 1, so it retains the full leading reciprocal
mass, while its zero count is only O(T/log^2 T).  This makes the accumulated
Bessel entropy visibly lower order at the critical tilt lambda_T~T/log T.
-/
def faceCoreHeight (H : ℕ) : ℝ :=
  faceHeight H / (faceLogScale H) ^ 3

def faceCoreIndex
    (H : ℕ) (i : Fin (positiveFaceWeightedPacket H).n) : Prop :=
  (positiveFaceWeightedPacket H).frequency i ≤ faceCoreHeight H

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

The first line says zeros below T/(log T)^3 retain the full leading reciprocal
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


/-- The finite Bessel positivity target is theoremic. -/
theorem besselI0AtLeastOne : BesselI0AtLeastOne :=
  modifiedBesselI0_ge_one

/--
Core-restricted Bessel lower bound. Coordinates outside the core are discarded
using I0>=1, avoiding an O(N(T)) constant loss from the Fejer edge.
-/
def FaceCoreBesselLower : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ H : ℕ,
      faceTilt H * faceCoreMass H - C * faceCoreEntropy H ≤
        (positiveFaceRequest 0 H).torusPressure


/-- The two scalar Bessel inequalities imply the core-restricted torus lower
bound. Coordinates outside the core contribute nonnegatively and are discarded. -/
theorem faceCoreBesselLower_of_bessel
    (hOne : BesselI0AtLeastOne)
    (hLin : LinearBesselLower) :
    FaceCoreBesselLower := by
  obtain ⟨C, hC, hLinC⟩ := hLin
  refine ⟨C, hC, ?_⟩
  intro H
  let P := positiveFaceWeightedPacket H
  let q := positiveFaceRequest 0 H
  have hw (i : Fin P.n) : 0 ≤ P.weight i := P.weight_nonneg i
  have hz (i : Fin P.n) : 0 ≤ faceTilt H * P.weight i := by
    exact mul_nonneg (by unfold faceTilt; positivity) (hw i)
  have hterm (i : Fin P.n) :
      (if faceCoreIndex H i then
          faceTilt H * P.weight i -
            C * (1 + Real.log (1 + faceTilt H * P.weight i))
        else 0)
        ≤ Real.log
            (modifiedBesselI0
              (faceTilt H * P.weight i)) := by
    by_cases hi : faceCoreIndex H i
    · simp only [hi, if_true]
      exact hLinC _ (hz i)
    · simp only [hi, if_false]
      exact Real.log_nonneg (hOne _)
  have hsum :
      ∑ i : Fin P.n,
          (if faceCoreIndex H i then
              faceTilt H * P.weight i -
                C * (1 + Real.log (1 + faceTilt H * P.weight i))
            else 0)
        ≤
      ∑ i : Fin P.n,
        Real.log (modifiedBesselI0 (faceTilt H * P.weight i)) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hright :
      (∑ i : Fin P.n,
        Real.log (modifiedBesselI0 (faceTilt H * P.weight i))) =
        q.torusPressure := by
    unfold q GibbsRequest.torusPressure positiveFaceRequest
    dsimp
    apply Finset.sum_congr rfl
    intro i _
    rw [WeightedPhasePacket.radius_toPositiveSinePacket]
  have hleft :
      (∑ i : Fin P.n,
          (if faceCoreIndex H i then
              faceTilt H * P.weight i -
                C * (1 + Real.log (1 + faceTilt H * P.weight i))
            else 0))
        =
      faceTilt H * faceCoreMass H - C * faceCoreEntropy H := by
    unfold faceCoreMass faceCoreEntropy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : faceCoreIndex H i <;> simp [hi]
  rw [hleft, hright] at hsum
  exact hsum


/-- The face-core Bessel pressure lower bound has no remaining scalar input. -/
theorem faceCoreBesselLower :
    FaceCoreBesselLower :=
  faceCoreBesselLower_of_bessel besselI0AtLeastOne linearBesselLower

/--
The theoremic face-saturation route after the core split.
This proposition names the exact finite/classical obligations and does not add
another research root.
-/
def FaceSaturationSupport : Prop :=
  FaceCoreAsymptotics


/-- Core mass and entropy asymptotics plus the core Bessel lower bound imply
the full deterministic torus saturation statement. -/
theorem faceTorusSaturation_of_core
    (hAsym : FaceCoreAsymptotics)
    (hCore : FaceCoreBesselLower) :
    FaceTorusSaturation := by
  obtain ⟨C, hC, hCoreBound⟩ := hCore
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  let δ : ℝ := ε / (2 * (C + 1))
  have hC1 : 0 < C + 1 := by linarith
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨Nm, hNm⟩ := hAsym.1 (ε / 2) hhalf
  obtain ⟨Ne, hNe⟩ := hAsym.2 δ hδ
  refine ⟨max Nm Ne, ?_⟩
  intro H hH
  have hm := hNm H ((le_max_left Nm Ne).trans hH)
  have he := hNe H ((le_max_right Nm Ne).trans hH)
  have htilt : 0 ≤ faceTilt H := by
    unfold faceTilt
    positivity
  have hmass :
      faceTilt H *
          ((positiveFaceWeightedPacket H).mass -
            ε / 2 * (faceLogScale H) ^ 2) ≤
        faceTilt H * faceCoreMass H := by
    apply mul_le_mul_of_nonneg_left _ htilt
    linarith
  have hent :
      C * faceCoreEntropy H ≤
        faceTilt H * (ε / 2 * (faceLogScale H) ^ 2) := by
    have hCe :
        C * faceCoreEntropy H ≤
          C * (δ * faceTilt H * (faceLogScale H) ^ 2) :=
      mul_le_mul_of_nonneg_left he hC
    have hratio : C * δ ≤ ε / 2 := by
      dsimp [δ]
      rw [div_eq_mul_inv]
      have hfrac : C / (C + 1) ≤ 1 := by
        exact (div_le_one hC1).2 (by linarith)
      calc
        C * (ε * (2 * (C + 1))⁻¹)
            = (ε / 2) * (C / (C + 1)) := by
                field_simp [hC1.ne']
                ring
        _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left hfrac hhalf.le
        _ = ε / 2 := by ring
    calc
      C * faceCoreEntropy H
        ≤ C * (δ * faceTilt H * (faceLogScale H) ^ 2) := hCe
      _ = (C * δ) * (faceTilt H * (faceLogScale H) ^ 2) := by ring
      _ ≤ (ε / 2) * (faceTilt H * (faceLogScale H) ^ 2) := by
        apply mul_le_mul_of_nonneg_right hratio
        positivity
      _ = faceTilt H * (ε / 2 * (faceLogScale H) ^ 2) := by ring
  have hcore := hCoreBound H
  calc
    faceTilt H *
        ((positiveFaceWeightedPacket H).mass -
          ε * (faceLogScale H) ^ 2)
      =
        faceTilt H *
          ((positiveFaceWeightedPacket H).mass -
            ε / 2 * (faceLogScale H) ^ 2) -
        faceTilt H * (ε / 2 * (faceLogScale H) ^ 2) := by ring
    _ ≤ faceTilt H * faceCoreMass H -
        faceTilt H * (ε / 2 * (faceLogScale H) ^ 2) := by
          linarith
    _ ≤ faceTilt H * faceCoreMass H - C * faceCoreEntropy H := by
          linarith
    _ ≤ (positiveFaceRequest 0 H).torusPressure := hcore


/-- Once the classical core mass/entropy asymptotics are supplied, torus
saturation is completely theoremic. -/
theorem faceTorusSaturation_of_asymptotics
    (hAsym : FaceCoreAsymptotics) :
    FaceTorusSaturation :=
  faceTorusSaturation_of_core hAsym faceCoreBesselLower

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
