import Spine.PeriodDensity
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Lift an almost-everywhere threshold through the rotated fundamental
domain. Only countably many translates of the exceptional set are used. -/

namespace SteklovOdd

open Set Filter MeasureTheory

theorem sun_axis_cut {E : Set ℝ} {β τ : ℝ} {g u : ℝ → ℝ}
    (hg : Function.Periodic g (2*Real.pi))
    (hu : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, g (x+β) = u |x|)
    (hcut : ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
      (τ^2 < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < τ^2 → x ∉ E)) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      (τ^2 < u |x| ^ 2 → diskDensity E (x+β) = 1) ∧
      (u |x| ^ 2 < τ^2 → diskDensity E (x+β) = 0) := by
  let P (x : ℝ) := x ∈ Ico (0 : ℝ) (2*Real.pi) →
    (τ^2 < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < τ^2 → x ∉ E)
  have he : ∀ᵐ x ∂(volume : Measure ℝ), P x :=
    (ae_restrict_iff' measurableSet_Ico).mp hcut
  have ht (n : ℤ) : ∀ᵐ x ∂(volume : Measure ℝ), P (x+β-n • (2*Real.pi)) := by
    have hs := (Measure.measurePreserving_sub_right (volume : Measure ℝ)
      (n • (2*Real.pi))).quasiMeasurePreserving.ae he
    exact (Measure.measurePreserving_add_right (volume : Measure ℝ) β).quasiMeasurePreserving.ae hs
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ae_all_iff.mpr ht] with x hx
  intro hi
  let y := toIcoMod Real.two_pi_pos 0 (x+β)
  have hy : y ∈ Ico (0 : ℝ) (2*Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 (x+β)
  have hp : P y := hx (toIcoDiv Real.two_pi_pos 0 (x+β))
  have hc := hp hy
  have hgy : g (x+β) = g y := by
    simpa only [toIcoMod_add_toIcoDiv_zsmul] using
      hg.zsmul (toIcoDiv Real.two_pi_pos 0 (x+β)) (toIcoMod Real.two_pi_pos 0 (x+β))
  rw [← hgy, hu x hi] at hc
  constructor
  · intro h
    exact indicator_of_mem (hc.1 h) (fun _ => (1 : ℝ))
  · intro h
    exact indicator_of_notMem (hc.2 h) (fun _ => (1 : ℝ))

#print axioms sun_axis_cut

end SteklovOdd
