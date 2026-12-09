import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.Definitions_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Finite frequency packet with explicitly nonnegative phase weights. -/
structure WeightedPhasePacket where
  n : ℕ
  frequency : Fin n → ℝ
  weight : Fin n → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i

/-- Positive-face defect. -/
def WeightedPhasePacket.positiveDefect
    (P : WeightedPhasePacket) (t : ℝ) : ℝ :=
  ∑ i : Fin P.n, P.weight i * (1 + Real.sin (P.frequency i * t))

/-- Negative-face defect. -/
def WeightedPhasePacket.negativeDefect
    (P : WeightedPhasePacket) (t : ℝ) : ℝ :=
  ∑ i : Fin P.n, P.weight i * (1 - Real.sin (P.frequency i * t))

/-- Total positive phase weight. -/
def WeightedPhasePacket.mass (P : WeightedPhasePacket) : ℝ :=
  ∑ i : Fin P.n, P.weight i

theorem WeightedPhasePacket.mass_nonneg (P : WeightedPhasePacket) :
    0 ≤ P.mass := by
  unfold WeightedPhasePacket.mass
  exact Finset.sum_nonneg fun i _ => P.weight_nonneg i

theorem WeightedPhasePacket.positiveDefect_nonneg
    (P : WeightedPhasePacket) (t : ℝ) :
    0 ≤ P.positiveDefect t := by
  unfold WeightedPhasePacket.positiveDefect
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (P.weight_nonneg i)
    (by linarith [Real.neg_one_le_sin (P.frequency i * t)])

theorem WeightedPhasePacket.negativeDefect_nonneg
    (P : WeightedPhasePacket) (t : ℝ) :
    0 ≤ P.negativeDefect t := by
  unfold WeightedPhasePacket.negativeDefect
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (P.weight_nonneg i)
    (by linarith [Real.sin_le_one (P.frequency i * t)])


/-- Convert a nonnegative weighted phase packet into the positive-face sine packet. -/
def WeightedPhasePacket.toPositiveSinePacket
    (P : WeightedPhasePacket) : FinitePhasePacket where
  n := P.n
  frequency := P.frequency
  coefficient := fun i =>
    { cosine := 0
      sine := -P.weight i }


/-- The coefficient radius of the positive-face sine packet is exactly its
nonnegative phase weight. -/
theorem WeightedPhasePacket.radius_toPositiveSinePacket
    (P : WeightedPhasePacket) (i : Fin P.n) :
    (P.toPositiveSinePacket.coefficient i).radius = P.weight i := by
  unfold WeightedPhasePacket.toPositiveSinePacket HarmonicCoefficient.radius
  simp only [zero_pow, zero_add, neg_sq]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (P.weight_nonneg i)]

/--
Exact amplitude-defect identity:
the positive-face sine signal equals total mass minus positive defect.
-/
theorem WeightedPhasePacket.signal_toPositiveSinePacket
    (P : WeightedPhasePacket) (t : ℝ) :
    P.toPositiveSinePacket.signal t =
      P.mass - P.positiveDefect t := by
  unfold WeightedPhasePacket.toPositiveSinePacket
    FinitePhasePacket.signal WeightedPhasePacket.mass
    WeightedPhasePacket.positiveDefect
  simp only [zero_mul, zero_add]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact scalar cubic sign-transfer identity. -/
theorem cubic_sign_transfer_identity (θ : ℝ) :
    1 - Real.sin (3 * θ) =
      (1 + Real.sin θ) * (1 - 2 * Real.sin θ) ^ 2 := by
  rw [Real.sin_three_mul]
  ring

/-- The exact cubic identity yields the uniform scalar factor nine. -/
theorem cubic_sign_transfer_le (θ : ℝ) :
    1 - Real.sin (3 * θ) ≤ 9 * (1 + Real.sin θ) := by
  have hp : 0 ≤ 1 + Real.sin θ := by
    linarith [Real.neg_one_le_sin θ]
  have hq : 0 ≤ 2 - Real.sin θ := by
    linarith [Real.sin_le_one θ]
  have hprod := mul_nonneg hp hq
  have hsq : (1 - 2 * Real.sin θ) ^ 2 ≤ 9 := by
    nlinarith
  calc
    1 - Real.sin (3 * θ)
        = (1 + Real.sin θ) * (1 - 2 * Real.sin θ) ^ 2 :=
          cubic_sign_transfer_identity θ
    _ ≤ (1 + Real.sin θ) * 9 :=
      mul_le_mul_of_nonneg_left hsq hp
    _ = 9 * (1 + Real.sin θ) := by ring

/--
Weighted ordinary sign transfer.  One positive-face witness gives the
negative-face witness at triple time with no second recurrence hypothesis.
-/
theorem WeightedPhasePacket.negativeDefect_triple_le
    (P : WeightedPhasePacket) (t : ℝ) :
    P.negativeDefect (3 * t) ≤ 9 * P.positiveDefect t := by
  unfold WeightedPhasePacket.negativeDefect WeightedPhasePacket.positiveDefect
  calc
    ∑ i : Fin P.n,
        P.weight i * (1 - Real.sin (P.frequency i * (3 * t)))
      ≤
        ∑ i : Fin P.n,
          P.weight i * (9 * (1 + Real.sin (P.frequency i * t))) := by
            apply Finset.sum_le_sum
            intro i _
            have harg :
                P.frequency i * (3 * t) =
                  3 * (P.frequency i * t) := by ring
            rw [harg]
            exact mul_le_mul_of_nonneg_left
              (cubic_sign_transfer_le (P.frequency i * t))
              (P.weight_nonneg i)
    _ = 9 *
        ∑ i : Fin P.n,
          P.weight i * (1 + Real.sin (P.frequency i * t)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
