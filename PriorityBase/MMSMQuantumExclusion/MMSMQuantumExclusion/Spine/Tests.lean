import MMSMQuantumExclusion.Spine.Action
import MMSMQuantumExclusion.Spine.Annuli
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
BX41 and BX44. The input X is the measured normalized annular dissipation
from the cutoff trajectories. Index zero is unused. The two deterministic
alternatives from (92) are separate, so only the first is needed for (101).
-/

noncomputable section
open Filter MeasureTheory BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped Topology
set_option autoImplicit false

namespace MMSMQuantumExclusion

universe u

variable {D : Type u} [MeasurableSpace D] (X : ℕ → D → ℝ)

def logSum (N : ℕ) (a : D) : ℝ :=
  ∑ j ∈ Finset.range N, Real.log (1 + X (j + 1) a)

theorem logSum_measurable (hm : ∀ j, Measurable (X j)) (N : ℕ) :
    Measurable (logSum X N) := by
  induction N with
  | zero =>
    unfold logSum
    simp only [Finset.range_zero, Finset.sum_empty]
    exact measurable_const
  | succ N ih =>
    have he : logSum X (N+1) =
        fun a => logSum X N a + Real.log (1 + X (N+1) a) := by
      funext a
      simp only [logSum, Finset.sum_range_succ]
    rw [he]
    exact ih.add (Real.measurable_log.comp (measurable_const.add (hm (N+1))))

theorem logSum_nonneg (h0 : ∀ j a, 0 ≤ X j a) (N : ℕ) (a : D) :
    0 ≤ logSum X N a := by
  unfold logSum
  apply Finset.sum_nonneg
  intro j _
  exact Real.log_nonneg (le_add_of_nonneg_right (h0 (j+1) a))

/-- The deterministic input can be supplied before taking logarithms. -/
theorem logSum_bound (h0 : ∀ j a, 0 ≤ X j a) (a : D)
    (hb : ∃ K : ℝ, ∀ N : ℕ, (∑ j ∈ Finset.range N, X (j + 1) a) ≤ K) :
    ∃ K : ℝ, ∀ N, logSum X N a ≤ K := by
  obtain ⟨K, hK⟩ := hb
  refine ⟨K, fun N => le_trans ?_ (hK N)⟩
  unfold logSum
  apply Finset.sum_le_sum
  intro j _
  have hp := add_pos_of_pos_of_nonneg (zero_lt_one : (0 : ℝ) < 1) (h0 (j+1) a)
  exact (Real.log_le_sub_one_of_pos hp).trans
    (le_of_eq (add_sub_cancel_left (1 : ℝ) (X (j+1) a)))

variable (μ : Measure D) [IsProbabilityMeasure μ] (U : Evolution D)
  {ν : MMSM.RealViscosity}

/-- No expectation of the datum-dependent upper bound is used. -/
theorem logSum_of_zero (h : U.Calibrated ν) (hz : ZeroDefect μ (U.action ν))
    (n : ℕ) (hm : ∀ j, Measurable (X j)) (h0 : ∀ j a, 0 ≤ X j a)
    (hb : ∀ a ∈ U.survives n, ∃ K : ℝ, ∀ N, logSum X N a ≤ K) :
    (∀ᵐ a ∂μ, ∃ K : ℝ, ∀ N, logSum X N a ≤ K) ∧
    (∀ᵐ a ∂μ, Tendsto (fun N => logSum X N a / (N : ℝ)) atTop (𝓝 0)) ∧
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun N => ∫ a, min 1 (logSum X N a / t N) ∂μ) atTop (𝓝 0) := by
  have hn := (U.zero_iff_survival μ h).mp hz n
  have he := annuli_bx44 hn (logSum_measurable X hm) (logSum_nonneg X h0) hb
  exact ⟨he.1, he.2.1, fun _ ht =>
    annuli_any_normalizer hn (logSum_measurable X hm) (logSum_nonneg X h0) hb ht⟩

/-- All horizons in one cell. The lower bound on failure enters the converse. -/
theorem zero_iff_clipped (h : U.Calibrated ν)
    (Y : ℕ → ℕ → D → ℝ) (t : ℕ → ℕ → ℝ)
    (hs : ∀ n, MeasurableSet (U.survives n))
    (hm : ∀ n j, Measurable (Y n j)) (h0 : ∀ n j a, 0 ≤ Y n j a)
    (hb : ∀ n, ∀ a ∈ U.survives n, ∃ K : ℝ, ∀ N, logSum (Y n) N a ≤ K)
    (ht0 : ∀ n N, 0 ≤ t n N) (ht : ∀ n, Tendsto (t n) atTop atTop)
    (hf : ∀ n, ∀ a ∉ U.survives n, ∀ c : ℝ, c < 1 →
      ∀ᶠ N in atTop, c < logSum (Y n) N a / t n N) :
    ZeroDefect μ (U.action ν) ↔ ∀ n,
      Tendsto (fun N => ∫ a, min 1 (logSum (Y n) N a / t n N) ∂μ) atTop (𝓝 0) := by
  refine (U.zero_iff_survival μ h).trans (forall_congr' fun n => ?_)
  exact annuli_zero_iff (hs n) (logSum_measurable (Y n) (hm n))
    (logSum_nonneg (Y n) (h0 n)) (hb n) (ht0 n) (ht n) (hf n)

end MMSMQuantumExclusion
end
