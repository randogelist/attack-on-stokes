import Mathlib

/-!
PAP-687 prelean: coefficient-aware finite packet Cauchy-Schwarz.

The module gives the standard L2 pairing receiver independently
of the analytic estimate that supplies the coefficient energy.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {X : Type*} [Fintype X]

/-- Squared L2 mass of a finite complex packet. -/
def packetEnergy (a : X → ℂ) : ℝ :=
  ∑ x : X, ‖a x‖ ^ 2

/-- Finite packet pairing. -/
def packetPairing (a b : X → ℂ) : ℂ :=
  ∑ x : X, a x * star (b x)

/-- Cauchy-Schwarz bounds the packet pairing by the two L2 norms. -/
theorem packetPairing_norm_le
    (a b : X → ℂ) :
    ‖packetPairing a b‖ ≤
      Real.sqrt (packetEnergy a) * Real.sqrt (packetEnergy b) := by
  classical
  unfold packetPairing packetEnergy
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (s := Finset.univ) (f := fun x => ‖a x‖) (g := fun x => ‖b x‖)
  have hnonneg : 0 ≤ ∑ x : X, ‖a x‖ ^ 2 := by
    exact Finset.sum_nonneg fun x hx => sq_nonneg _
  have hnonneg' : 0 ≤ ∑ x : X, ‖b x‖ ^ 2 := by
    exact Finset.sum_nonneg fun x hx => sq_nonneg _
  calc
    ‖∑ x : X, a x * star (b x)‖
      ≤ ∑ x : X, ‖a x‖ * ‖b x‖ := by
        exact norm_sum_le_of_le _ (fun x hx => by rw [norm_mul, norm_star])
    _ ≤ Real.sqrt (∑ x : X, ‖a x‖ ^ 2) *
        Real.sqrt (∑ x : X, ‖b x‖ ^ 2) := by
          exact Real.sum_mul_sq_le_sqrt_mul_sqrt _ _

end Erdos687Jacobs.Spine.PAP687
