import Spine.PAP687.RestrictedRamanujanGram
import Spine.PAP687.RestrictedGramQuadratic

/-!
PAP-687 prelean: operator form of the rough-number CRT Gram
discrepancy. The operator norm estimate remains the single
arithmetic WX obligation.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {B : Type*} [Fintype B]

/-- Action of the rough CRT discrepancy matrix on coefficients. -/
def roughDiscrepancyAction
    (packet : B → ℤ → ℝ) (S : Finset ℤ)
    (N : ℕ) (K : B → B → ℝ) (v : B → ℂ) : B → ℂ :=
  fun b => ∑ b' : B,
    (roughCRTDiscrepancy packet S N K b b' : ℂ) * v b'

/-- Squared counting norm of a finite complex vector. -/
def finiteVectorEnergy (v : B → ℂ) : ℝ :=
  ∑ b : B, ‖v b‖ ^ 2

/-- Operator-norm certificate for the rough Gram discrepancy. -/
structure RoughDiscrepancyOperatorCertificate
    (packet : B → ℤ → ℝ) (S : Finset ℤ)
    (N : ℕ) (K : B → B → ℝ) where
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  estimate : ∀ v,
    finiteVectorEnergy
      (roughDiscrepancyAction packet S N K v) ≤
        constant ^ 2 * finiteVectorEnergy v

/-- The certificate gives the required finite L2 action estimate. -/
theorem roughDiscrepancy_energy_bound
    (packet : B → ℤ → ℝ) (S : Finset ℤ)
    (N : ℕ) (K : B → B → ℝ)
    (C : RoughDiscrepancyOperatorCertificate packet S N K)
    (v : B → ℂ) :
    finiteVectorEnergy
      (roughDiscrepancyAction packet S N K v) ≤
        C.constant ^ 2 * finiteVectorEnergy v :=
  C.estimate v

/-- Quadratic pairing of the discrepancy with a coefficient vector. -/
def roughDiscrepancyPairing
    (packet : B → ℤ → ℝ) (S : Finset ℤ)
    (N : ℕ) (K : B → B → ℝ) (v : B → ℂ) : ℂ :=
  ∑ b : B, star (v b) *
    roughDiscrepancyAction packet S N K v b

end Erdos687Jacobs.Spine.PAP687
