import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMean
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXRight

/-!
# WX-06, stage 1. Signed comparisons with vanishing upper error

Use the sequences in the given readout. The test only needs arbitrarily
late prefixes for each positive tolerance. No common set of prefixes for
different objects is needed. This is the original-readout part of BX-09.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter MeasureTheory
open scoped Topology

variable {Z : ℂ → Prop} {B R A : ℕ → ℝ}

/-- The exact per-object conclusion requested by H-06. -/
def Budget (B R A : ℕ → ℝ) : Prop :=
  ∀ J : ℕ, ∃ j ≥ J, B j * (R j - A j) ≤ 1

/-- Prefix lengths start at two to avoid log 1. -/
def MeanTest (B R A : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n ≥ max N 2,
    logAverage (reciprocalExcess B R A) n ≤ η

theorem budget_iff_line (W : AxisReadout Z B R A) :
    Budget B R A ↔ ∀ s, Z s → s.re = (1:ℝ)/2 := by
  simpa only [Budget, frequently_atTop] using W.iff_sparse.symm

/-- Support and the gap identity make the signed excess exactly -B on the line. -/
theorem signed_mean_atBot (W : AxisReadout Z B R A)
    (line : ∀ s, Z s → s.re = (1:ℝ)/2) :
    Tendsto (logAverage (reciprocalExcess B R A)) atTop atBot := by
  have eq (j : ℕ) : reciprocalExcess B R A j = -B j := by
    have hz : axisKernel (B j) =ᵐ[W.divisor] (fun _ => 0) := by
      filter_upwards [W.support] with p hp
      obtain ⟨s, hs, he⟩ := hp
      simp [axisKernel, he, line s hs]
    have gap : R j - A j = 0 := by
      rw [W.gap, integral_congr_ae hz, integral_zero]
    rw [reciprocalExcess, gap, mul_zero, zero_sub, mul_neg, mul_one]
  refine tendsto_atBot.2 fun K => ?_
  have hu : ∀ᶠ j in atTop, reciprocalExcess B R A j ≤ K - 1 := by
    filter_upwards [W.grows.eventually (eventually_ge_atTop (1-K))] with j hj
    rw [eq j]
    linarith
  exact (logAverage_eventually_lt hu (sub_lt_self K zero_lt_one)).mono fun _ hn => hn.le

/-- A single off-line mark separates all sufficiently late means from zero. -/
theorem signed_mean_obstruction (W : AxisReadout Z B R A)
    {s : ℂ} (hs : Z s) (hne : s.re ≠ 1/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, η < logAverage (reciprocalExcess B R A) n := by
  obtain ⟨ε, hε, h⟩ := W.reciprocal_excess_eventual hs hne
  exact ⟨ε/2, half_pos hε,
    logAverage_eventually_gt (h.mono fun _ hj => hj.le) (half_lt_self hε)⟩

theorem budget_iff_meanTest (W : AxisReadout Z B R A) :
    Budget B R A ↔ MeanTest B R A := by
  refine (budget_iff_line W).trans ?_
  constructor
  · intro line η _ N
    have h := (signed_mean_atBot W line).eventually (eventually_le_atBot η)
    exact ((eventually_ge_atTop (max N 2)).and h).exists
  · intro test s hs
    by_contra hn
    obtain ⟨η, hη, ht⟩ := signed_mean_obstruction W hs hn
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht
    obtain ⟨n, hn, hu⟩ := test η hη N
    exact hu.not_gt (hN n ((le_max_left N 2).trans hn))

/-- The comparison and both upper errors must hold on the same prefix. -/
theorem budget_of_comparison (W : AxisReadout Z B R A)
    {V e : ℕ → ℝ} {c δ : ℝ} (hcost : c + δ ≤ 0)
    (witness : ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n ≥ max N 2,
      logAverage (reciprocalExcess B R A) n ≤ V n + e n ∧
        V n ≤ c + η ∧ e n ≤ δ + η) :
    Budget B R A := by
  apply (budget_iff_meanTest W).mpr
  intro η hη N
  obtain ⟨n, hn, hm, hv, he⟩ := witness (η/2) (half_pos hη) N
  exact ⟨n, hn, by linarith only [hm, hv, he, hcost]⟩

theorem budget_of_vanishing_mean_error (W : AxisReadout Z B R A)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∃ᶠ n in atTop, logAverage (reciprocalExcess B R A) n ≤ e n) :
    Budget B R A := by
  apply (budget_iff_meanTest W).mpr
  intro η hη N
  have ht : ∀ᶠ n in atTop, e n < η := he.eventually (Iio_mem_nhds hη)
  obtain ⟨n, hn, hu, hl⟩ := frequently_atTop.mp (h.and_eventually ht) (max N 2)
  exact ⟨n, hn, hu.trans hl.le⟩

theorem budget_of_reciprocal_error (W : AxisReadout Z B R A)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∃ᶠ j in atTop, B j * (R j - A j) ≤ 1 + e j / B j) :
    Budget B R A :=
  frequently_atTop.mp (W.sparse_of_reciprocal_error he h)

end Secondgen.Admission.OddURH.WX06

end
