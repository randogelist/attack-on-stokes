import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreKronecker_uncompiled
import MontgomeryTheoremPackage.Spine.WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.SUB_PACKAGE_MAIN_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Untapered reciprocal-zero weight on one canonical full face coordinate. -/
noncomputable def positiveFaceUntaperedWeight
    (H : ℕ) (i : Fin (positiveFaceWeightedPacket H).n) : ℝ :=
  (analyticOrderNatAt riemannZeta
      (positiveFaceIndexEquivZero H i).1 : ℝ) *
    (2 / (positiveFaceWeightedPacket H).frequency i)

/-- Untapered reciprocal defect restricted to the stretched-log core. -/
noncomputable def positiveFaceCoreUntaperedDefect
    (H : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if positiveFaceCoreIndex H i then
      positiveFaceUntaperedWeight H i *
        (1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t))
    else 0

/-- Untapered reciprocal mass restricted to the stretched-log core. -/
noncomputable def positiveFaceCoreUntaperedMass (H : ℕ) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if positiveFaceCoreIndex H i then
      positiveFaceUntaperedWeight H i
    else 0

theorem positiveFaceUntaperedWeight_nonneg
    (H : ℕ) (i : Fin (positiveFaceWeightedPacket H).n) :
    0 ≤ positiveFaceUntaperedWeight H i := by
  unfold positiveFaceUntaperedWeight
  have hγ :
      0 < (positiveFaceWeightedPacket H).frequency i := by
    rw [positiveFace_frequency_eq_zero_im]
    exact (positiveFaceIndexEquivZero H i).property.2.2.1
  positivity

/-- The canonical Fejer face weight is at most the untapered reciprocal weight. -/
theorem positiveFace_weight_le_untapered
    (H : ℕ) (i : Fin (positiveFaceWeightedPacket H).n) :
    (positiveFaceWeightedPacket H).weight i ≤
      positiveFaceUntaperedWeight H i := by
  rw [positiveFace_weight_eq_zero_formula]
  unfold positiveFaceUntaperedWeight
  rw [positiveFace_frequency_eq_zero_im]
  let s := positiveFaceIndexEquivZero H i
  let γ := s.1.im
  let m : ℝ := analyticOrderNatAt riemannZeta s.1
  have hγ : 0 < γ := s.property.2.2.1
  have hγT : γ ≤ faceHeight H := s.property.2.2.2
  have hT : 0 < faceHeight H := by
    unfold faceHeight
    positivity
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  have htaper : 0 ≤ 1 - γ / faceHeight H ∧
      1 - γ / faceHeight H ≤ 1 := by
    constructor
    · exact sub_nonneg.mpr ((div_le_one hT).2 hγT)
    · have hdiv : 0 ≤ γ / faceHeight H := div_nonneg hγ.le hT.le
      linarith
  dsimp [s, γ, m]
  have hbase : 0 ≤ 2 / γ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left htaper.2 hbase]

/-- Tapering can only decrease the positive phase defect on the core. -/
theorem positiveFaceCoreDefect_le_untapered
    (H : ℕ) (t : ℝ) :
    positiveFaceCoreDefect H t ≤
      positiveFaceCoreUntaperedDefect H t := by
  unfold positiveFaceCoreDefect positiveFaceCoreUntaperedDefect
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : positiveFaceCoreIndex H i
  · simp only [hi, ↓reduceIte]
    have hphase :
        0 ≤ 1 + Real.sin
          ((positiveFaceWeightedPacket H).frequency i * t) := by
      linarith [Real.neg_one_le_sin
        ((positiveFaceWeightedPacket H).frequency i * t)]
    exact mul_le_mul_of_nonneg_right
      (positiveFace_weight_le_untapered H i) hphase
  · simp [hi]

/--
Safe literature-port target for Lamzouri's SHARP lower-tail argument on the
stretched-log core.

Unlike the old translated-block MGF interface, this matches the actual proof
shape: a central witness in [sqrt(Y), Y-sqrt(Y)] for Y=faceBlockY.
-/
def CoreEffectiveLIToSharpUntaperedHit : Prop :=
  CanonicalFaceCoreEffectiveLI →
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t : ℝ,
            Real.sqrt (faceBlockY slack H) < t ∧
            t < faceBlockY slack H -
              Real.sqrt (faceBlockY slack H) ∧
            positiveFaceCoreUntaperedDefect H t ≤
              ε * (faceLogScale H) ^ 2

/--
A sharp untapered core hit immediately supplies the tapered core hit.
-/
theorem sharpUntaperedHit_to_coreHit
    (hSharp :
      ∀ slack : ℕ,
        ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ H : ℕ,
            N ≤ H →
            positiveFaceActive H →
            ∃ t : ℝ,
              Real.sqrt (faceBlockY slack H) < t ∧
              t < faceBlockY slack H -
                Real.sqrt (faceBlockY slack H) ∧
              positiveFaceCoreUntaperedDefect H t ≤
                ε * (faceLogScale H) ^ 2) :
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t : ℝ,
            Real.sqrt (faceBlockY slack H) < t ∧
            t < 2 * faceBlockY slack H + 1 ∧
            positiveFaceCoreDefect H t ≤
              ε * (faceLogScale H) ^ 2 := by
  intro slack ε hε
  obtain ⟨N, hN⟩ := hSharp slack ε hε
  refine ⟨N, ?_⟩
  intro H hH hActive
  obtain ⟨t, htlo, hthi, hdef⟩ := hN H hH hActive
  refine ⟨t, htlo, ?_, (positiveFaceCoreDefect_le_untapered H t).trans hdef⟩
  have hY : 0 < faceBlockY slack H := by
    unfold faceBlockY
    positivity
  have hsqrt : 0 ≤ Real.sqrt (faceBlockY slack H) := Real.sqrt_nonneg _
  linarith

/--
Sharp core large deviations plus the theoremic stretched-log tail supply the
optimized retained WA05 phase witness.
-/
theorem coreSharpHit_to_WA05Optimized
    (hTail : FaceCoreTailMassNegligible)
    (hSharp :
      ∀ slack : ℕ,
        ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ H : ℕ,
            N ≤ H →
            positiveFaceActive H →
            ∃ t : ℝ,
              Real.sqrt (faceBlockY slack H) < t ∧
              t < faceBlockY slack H -
                Real.sqrt (faceBlockY slack H) ∧
              positiveFaceCoreUntaperedDefect H t ≤
                ε * (faceLogScale H) ^ 2) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.OptimizedHolds := by
  intro slack ε hε
  obtain ⟨Nt, hNt⟩ := hTail (ε / 4) (by linarith)
  obtain ⟨Nc, hNc⟩ := hSharp slack (ε / 2) (by linarith)
  refine ⟨max Nt Nc, ?_⟩
  intro H hH hActive
  have htail := hNt H ((le_max_left Nt Nc).trans hH)
  obtain ⟨t, htlo, hthi, hcoreUntapered⟩ :=
    hNc H ((le_max_right Nt Nc).trans hH) hActive
  have hcore :
      positiveFaceCoreDefect H t ≤
        (ε / 2) * (faceLogScale H) ^ 2 :=
    (positiveFaceCoreDefect_le_untapered H t).trans hcoreUntapered
  have hfull := faceCoreToFullDefectBridge H t
  have hdef :
      (positiveFaceWeightedPacket H).positiveDefect t ≤
        ε * (faceLogScale H) ^ 2 := by
    calc
      _ ≤ positiveFaceCoreDefect H t + 2 * positiveFaceTailMass H := hfull
      _ ≤
          (ε / 2) * (faceLogScale H) ^ 2 +
            2 * ((ε / 4) * (faceLogScale H) ^ 2) := by
              exact add_le_add hcore
                (mul_le_mul_of_nonneg_left htail (by norm_num))
      _ = _ := by ring
  refine ⟨t, htlo, ?_, hdef⟩
  have hY : 0 < faceBlockY slack H := by
    unfold faceBlockY
    positivity
  have hsqrt : 0 ≤ Real.sqrt (faceBlockY slack H) := Real.sqrt_nonneg _
  linarith

/--
Complete conditional face chain from the safe core ELI donor and its literal
Lamzouri transport target.
-/
theorem coreEffectiveLITransport_to_WA05Optimized
    (hTransport : CoreEffectiveLIToSharpUntaperedHit)
    (hCoreELI : CanonicalFaceCoreEffectiveLI)
    (hTail : FaceCoreTailMassNegligible) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.OptimizedHolds := by
  apply coreSharpHit_to_WA05Optimized hTail
  exact hTransport hCoreELI


end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
