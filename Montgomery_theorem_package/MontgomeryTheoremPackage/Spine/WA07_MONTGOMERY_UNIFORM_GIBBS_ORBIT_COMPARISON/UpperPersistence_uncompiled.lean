import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.BesselBounds_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Deterministic global Lipschitz budget for one finite trigonometric packet. -/
def FinitePhasePacket.lipschitzBudget (P : FinitePhasePacket) : ℝ :=
  ∑ i : Fin P.n,
    |P.frequency i| *
      (|(P.coefficient i).cosine| + |(P.coefficient i).sine|)

theorem FinitePhasePacket.lipschitzBudget_nonneg (P : FinitePhasePacket) :
    0 ≤ P.lipschitzBudget := by
  unfold FinitePhasePacket.lipschitzBudget
  positivity

/-- Exact deterministic Lipschitz estimate for the finite phase signal. -/
theorem FinitePhasePacket.abs_signal_sub_signal_le
    (P : FinitePhasePacket) (t u : ℝ) :
    |P.signal t - P.signal u| ≤
      P.lipschitzBudget * |t - u| := by
  unfold FinitePhasePacket.signal FinitePhasePacket.lipschitzBudget
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin P.n,
        ((P.coefficient i).cosine * Real.cos (P.frequency i * t) +
            (P.coefficient i).sine * Real.sin (P.frequency i * t) -
          ((P.coefficient i).cosine * Real.cos (P.frequency i * u) +
            (P.coefficient i).sine * Real.sin (P.frequency i * u)))|
      ≤ ∑ i : Fin P.n,
          |(P.coefficient i).cosine *
                Real.cos (P.frequency i * t) +
              (P.coefficient i).sine *
                Real.sin (P.frequency i * t) -
            ((P.coefficient i).cosine *
                Real.cos (P.frequency i * u) +
              (P.coefficient i).sine *
                Real.sin (P.frequency i * u))| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin P.n,
        |P.frequency i| *
          (|(P.coefficient i).cosine| + |(P.coefficient i).sine|) *
            |t - u| := by
      apply Finset.sum_le_sum
      intro i _
      let γ := P.frequency i
      let c := (P.coefficient i).cosine
      let s := (P.coefficient i).sine
      have hcos :
          |Real.cos (γ * t) - Real.cos (γ * u)| ≤
            |γ| * |t - u| := by
        calc
          |Real.cos (γ * t) - Real.cos (γ * u)|
            ≤ |γ * t - γ * u| :=
              Real.abs_cos_sub_cos_le _ _
          _ = |γ| * |t - u| := by
            rw [← mul_sub, abs_mul]
      have hsin :
          |Real.sin (γ * t) - Real.sin (γ * u)| ≤
            |γ| * |t - u| := by
        calc
          |Real.sin (γ * t) - Real.sin (γ * u)|
            ≤ |γ * t - γ * u| :=
              Real.abs_sin_sub_sin_le _ _
          _ = |γ| * |t - u| := by
            rw [← mul_sub, abs_mul]
      calc
        |c * Real.cos (γ * t) + s * Real.sin (γ * t) -
            (c * Real.cos (γ * u) + s * Real.sin (γ * u))|
          =
            |c * (Real.cos (γ * t) - Real.cos (γ * u)) +
              s * (Real.sin (γ * t) - Real.sin (γ * u))| := by
                congr 1
                ring
        _ ≤ |c| * |Real.cos (γ * t) - Real.cos (γ * u)| +
              |s| * |Real.sin (γ * t) - Real.sin (γ * u)| := by
                simpa only [abs_mul] using
                  abs_add_le
                    (c * (Real.cos (γ * t) - Real.cos (γ * u)))
                    (s * (Real.sin (γ * t) - Real.sin (γ * u)))
        _ ≤ |c| * (|γ| * |t - u|) +
              |s| * (|γ| * |t - u|) := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hcos (abs_nonneg c))
                  (mul_le_mul_of_nonneg_left hsin (abs_nonneg s))
        _ = |γ| * (|c| + |s|) * |t - u| := by ring
    _ = (∑ i : Fin P.n,
        |P.frequency i| *
          (|(P.coefficient i).cosine| + |(P.coefficient i).sine|)) *
          |t - u| := by
            rw [Finset.sum_mul]

/--
If a packet is high at one point, it remains high on the metric ball dictated
by its Lipschitz budget.
-/
theorem FinitePhasePacket.signal_ge_of_dist_le
    (P : FinitePhasePacket) {t₀ V δ t : ℝ}
    (hV : V ≤ P.signal t₀)
    (hδ : 0 ≤ δ)
    (ht :
      P.lipschitzBudget * |t - t₀| ≤ δ) :
    V - δ ≤ P.signal t := by
  have hdiff := P.abs_signal_sub_signal_le t t₀
  have habs : |P.signal t - P.signal t₀| ≤ δ :=
    hdiff.trans (by simpa [abs_sub_comm] using ht)
  have hlower : P.signal t₀ - δ ≤ P.signal t := by
    have := (abs_le.mp habs).1
    linarith
  linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
