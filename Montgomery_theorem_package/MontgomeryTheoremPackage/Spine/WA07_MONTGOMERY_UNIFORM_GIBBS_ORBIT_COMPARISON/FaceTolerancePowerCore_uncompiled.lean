import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAIH_uncompiled
import MontgomeryTheoremPackage.Spine.WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.SUB_PACKAGE_MAIN_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Tolerance-adapted power core U=T^(1-delta).

For each fixed requested phase-defect tolerance, delta may be chosen
proportionally small but fixed.  The zero dimension then drops by the
polynomial factor T^(-delta).
-/
def facePowerCoreHeight (δ : ℝ) (H : ℕ) : ℝ :=
  Real.rpow (faceHeight H) (1 - δ)

/-- Admissible power-core loss parameter. -/
def FacePowerCoreSlack (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 / 2

/--
Reciprocal-mass tail law for one fixed power core.

Riemann--von Mangoldt plus partial summation gives the asymptotic tail
fraction 1-(1-delta)^2 = 2delta-delta^2.
-/
def FacePowerCoreTailLaw : Prop :=
  ∀ δ : ℝ, FacePowerCoreSlack δ →
    ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
        let T := faceHeight H
        let U := facePowerCoreHeight δ H
        2 * ∑ s : ZetaCriticalZeroUpToHeight T,
              if U < s.1.im then
                (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im
              else 0
          ≤ ((2 * δ - δ ^ 2) / (2 * Real.pi) + η) *
              (1 + |Real.log T|) ^ 2

/--
Tolerance-adapted character AIH at the power core.

For every requested final defect epsilon, one may select a fixed delta>0
small enough that the omitted reciprocal mass costs at most epsilon/2.
Only the remaining core ordinates must satisfy the character-AIH law.
-/
def CanonicalFaceTolerancePowerCoreAIH : Prop :=
  ∀ slack : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, FacePowerCoreSlack δ ∧
        (2 * δ - δ ^ 2) / Real.pi < ε / 4 ∧
        ∀ H₀ : ℕ,
          ∃ H : ℕ, H₀ ≤ H ∧
            2 ≤ facePowerCoreHeight δ H ∧
            let U := facePowerCoreHeight δ H
            let Y := faceBlockY slack H
            ∀ k : ℕ, k ≤ criticalZeroCoordinateCount U →
              ∀ zero : Fin k → ZetaCriticalZeroUpToHeight U,
                ∀ sign : Fin k → Bool,
                  ¬ SignedTupleBalanced zero sign →
                    ‖⨍ t in (1 : ℝ)..Y,
                        Complex.exp
                          (Complex.I *
                            (((signedTupleFrequency zero sign) * t : ℝ) : ℂ))‖
                      ≤ Real.rpow Y (-2 / 3 : ℝ)

/--
Safe arithmetic provider using Lamzouri-style ELI only on the power core.

For fixed epsilon this uses at most N(T^(1-delta_epsilon)) coordinates, a
polynomially smaller system than the full zero family.
-/
def CanonicalFaceTolerancePowerCoreELI : Prop :=
  ∀ slack : ℕ,
    ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, FacePowerCoreSlack δ ∧
        (2 * δ - δ ^ 2) / Real.pi < ε / 4 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ H₀ : ℕ,
            ∃ H : ℕ, H₀ ≤ H ∧
              2 ≤ facePowerCoreHeight δ H ∧
              ∀ k :
                  ZetaCriticalZeroUpToHeight
                    (facePowerCoreHeight δ H) → ℤ,
                (∀ s, Int.natAbs (k s) ≤
                  criticalZeroCoordinateCount
                    (facePowerCoreHeight δ H)) →
                (∃ s, k s ≠ 0) →
                C * Real.exp
                    (-(Real.rpow (facePowerCoreHeight δ H)
                        (1 + faceELIEpsilon slack))) ≤
                  |∑ s :
                      ZetaCriticalZeroUpToHeight
                        (facePowerCoreHeight δ H),
                      (k s : ℝ) * s.1.im|

/-- Concrete power-core loss chosen from the requested final defect tolerance. -/
def facePowerCoreDelta (ε : ℝ) : ℝ :=
  min (1 / 4 : ℝ) (ε * Real.pi / 32)

theorem facePowerCoreDelta_slack
    {ε : ℝ} (hε : 0 < ε) :
    FacePowerCoreSlack (facePowerCoreDelta ε) := by
  unfold facePowerCoreDelta FacePowerCoreSlack
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · exact lt_min (by norm_num) (by positivity)
  · exact (min_le_left _ _).trans_lt (by norm_num)

theorem facePowerCoreDelta_tail_fraction
    {ε : ℝ} (hε : 0 < ε) :
    (2 * facePowerCoreDelta ε - (facePowerCoreDelta ε) ^ 2) /
        Real.pi < ε / 4 := by
  let δ := facePowerCoreDelta ε
  have hδ := facePowerCoreDelta_slack hε
  have hδ0 : 0 < δ := hδ.1
  have hδpi : δ ≤ ε * Real.pi / 32 := by
    dsimp [δ, facePowerCoreDelta]
    exact min_le_right _ _
  have hsquare : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hnum : 2 * δ - δ ^ 2 ≤ 2 * δ := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hdiv :
      (2 * δ - δ ^ 2) / Real.pi ≤
        (2 * δ) / Real.pi :=
    (div_le_div_iff₀ hp hp).2 (by simpa using hnum)
  have hsmall :
      (2 * δ) / Real.pi ≤ ε / 16 := by
    rw [div_le_iff₀ hp]
    nlinarith
  exact hdiv.trans_lt (hsmall.trans_lt (by linarith))

/-- Eventual admissibility of every fixed positive power core. -/
def FacePowerCoreEventuallyTwo : Prop :=
  ∀ δ : ℝ, FacePowerCoreSlack δ →
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      2 ≤ facePowerCoreHeight δ H

/--
Full Effective LI restricts to the tolerance-adapted power-core donor once the
elementary eventual-height fact is supplied.
-/
theorem effectiveLI_to_tolerancePowerCoreELI
    (hELI : CanonicalEffectiveLI)
    (hHeight : FacePowerCoreEventuallyTwo) :
    CanonicalFaceTolerancePowerCoreELI := by
  intro slack ε hε
  let δ := facePowerCoreDelta ε
  have hδ : FacePowerCoreSlack δ := by
    dsimp [δ]
    exact facePowerCoreDelta_slack hε
  have htail :
      (2 * δ - δ ^ 2) / Real.pi < ε / 4 := by
    dsimp [δ]
    exact facePowerCoreDelta_tail_fraction hε
  obtain ⟨C, hC, hGap⟩ :=
    hELI (faceELIEpsilon slack) (faceELIEpsilon_pos slack)
  obtain ⟨N, hN⟩ := hHeight δ hδ
  refine ⟨δ, hδ, htail, C, hC, ?_⟩
  intro H₀
  let H := max H₀ N
  have hH₀ : H₀ ≤ H := le_max_left _ _
  have hHN : N ≤ H := le_max_right _ _
  have hU : 2 ≤ facePowerCoreHeight δ H := hN H hHN
  refine ⟨H, hH₀, hU, ?_⟩
  intro k hk hknz
  exact hGap (facePowerCoreHeight δ H) hU k hk hknz

/--
Tolerance-power ELI to tolerance-power AIH is the same finite character
reduction as in the profile route, now on a fixed-power core selected after
epsilon is known.
-/
def TolerancePowerELIToAIH : Prop :=
  CanonicalFaceTolerancePowerCoreELI →
    CanonicalFaceTolerancePowerCoreAIH

/--
Direct literature/theorem-port target from tolerance-adapted AIH to the
minimal cofinal WA05 interface.
-/
def TolerancePowerAIHToWA05 : Prop :=
  FacePowerCoreTailLaw →
  CanonicalFaceTolerancePowerCoreAIH →
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.CofinalHolds

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
