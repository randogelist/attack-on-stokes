import BKQR_CERTIFICATE.Spine.Strip.Core
import Mathlib.Topology.MetricSpace.Contracting

/-!
A fixed point for the additive mixture, conditional on explicit local estimates.
The one-sided estimate only uses the real part of a fixed point.
All parameters use the same contraction after a real translation.
-/

noncomputable section

namespace BKQ.Certificate.Strip

open scoped NNReal

def diskDen (s : ℂ) : ℂ := riemannZeta s - riemannZeta (s - 1)

def diskH (s : ℂ) : ℂ := riemannZeta s / diskDen s

/-- Subtract the affine approximation to H, centering the parameter at 1/8. -/
def diskResidual (s : ℂ) : ℂ := s - center - (4 / 3 : ℂ) * (diskH s - 1 / 8)

/-- The three estimates still required from the analytic disk certificate.
The table gives |P₀ - 1/8| < .007. The desired bound for the residual follows
from (4/3)(.007 + .042 · .22 + .017 + .00005) < .045. For its Lipschitz
constant, the derivative estimate gives (4/3) · .195 = .26. -/
structure DiskBounds : Prop where
  den_ne : ∀ s : ℂ, InDisk s → diskDen s ≠ 0
  size : ∀ s : ℂ, InDisk s → ‖diskResidual s‖ ≤ 9 / 200
  variation : ∀ s t : ℂ, InDisk s → InDisk t →
    ‖diskResidual s - diskResidual t‖ ≤ (13 / 50 : ℝ) * ‖s - t‖

private def diskShift (u : ℝ) : ℝ := (4 / 3) * (u - 1 / 8)

private def diskStep (u : ℝ) (s : ℂ) : ℂ :=
  center + diskResidual s + (diskShift u : ℂ)

private theorem step_fixed_iff (u : ℝ) (s : ℂ) :
    diskStep u s = s ↔ diskH s = (u : ℂ) := by
  constructor
  · intro hf
    apply sub_eq_zero.mp
    calc
      diskH s - (u : ℂ) = -(3 / 4 : ℂ) * (diskStep u s - s) := by
        unfold diskStep diskResidual diskShift
        push_cast
        ring
      _ = 0 := by rw [hf, sub_self, mul_zero]
  · intro hu
    unfold diskStep diskResidual diskShift
    push_cast
    rw [hu]
    ring

private theorem fixed_blend_zero (h : DiskBounds) {u : ℝ} {s : ℂ} (hs : InDisk s)
    (hf : diskStep u s = s) : blend u s = 0 := by
  have hh := (step_fixed_iff u s).mp hf
  unfold diskH at hh
  have he := (div_eq_iff (h.den_ne s hs)).mp hh
  calc
    blend u s = riemannZeta s - (u : ℂ) * diskDen s := by
      unfold blend diskDen
      ring
    _ = 0 := sub_eq_zero.mpr he

private theorem step_mem (h : DiskBounds) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4)
    {s : ℂ} (hs : InDisk s) : InDisk (diskStep u s) := by
  have hshift : |diskShift u| ≤ 1 / 6 := by
    unfold diskShift
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : diskStep u s - center = diskResidual s + (diskShift u : ℂ) := by
    unfold diskStep
    ring
  unfold InDisk
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [h.size s hs]

private theorem step_sub (u : ℝ) (s t : ℂ) :
    diskStep u s - diskStep u t = diskResidual s - diskResidual t := by
  unfold diskStep
  ring

private theorem step_exists (h : DiskBounds) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    ∃ s : ℂ, InDisk s ∧ diskStep u s = s := by
  let B : Set ℂ := {s | InDisk s}
  have hclosed : IsClosed B := by
    change IsClosed {s : ℂ | ‖s - center‖ ≤ (22 / 100 : ℝ)}
    exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have hc : center ∈ B := by
    change ‖center - center‖ ≤ (22 / 100 : ℝ)
    norm_num
  have hmap : Set.MapsTo (diskStep u) B B := fun _ hs => step_mem h h0 h1 hs
  have hcon : ContractingWith (⟨13 / 50, by norm_num⟩ : ℝ≥0)
      (hmap.restrict (diskStep u) B B) := by
    constructor
    · change (13 / 50 : ℝ) < 1
      norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (diskStep u x.val) (diskStep u y.val) ≤
        (13 / 50 : ℝ) * dist x.val y.val
      rw [dist_eq_norm, dist_eq_norm, step_sub]
      exact h.variation x.val y.val x.property y.property
  obtain ⟨s, hs, hf, _⟩ := ContractingWith.exists_fixedPoint'
    hclosed.isComplete hmap hcon hc (edist_ne_top _ _)
  exact ⟨s, hs, hf.eq⟩

/-- A single zero and a one-sided estimate. No reflection or motion theorem. -/
theorem disk_lower (hd : DiskBounds) (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1 / 4) :
    ∃ s : ℂ, InDisk s ∧ blend u s = 0 ∧ 11 / 24 + 4 / 3 * u ≤ s.re := by
  obtain ⟨s, hs, hf⟩ := step_exists hd hu hv
  refine ⟨s, hs, fixed_blend_zero hd hs hf, ?_⟩
  have he := congrArg Complex.re hf
  simp only [diskStep, Complex.add_re, Complex.ofReal_re, diskShift] at he
  have hc : center.re = 67 / 100 := by norm_num [center, Complex.mul_re]
  have hr := (abs_le.mp ((Complex.abs_re_le_norm (diskResidual s)).trans (hd.size s hs))).1
  linarith only [he, hc, hr]

end BKQ.Certificate.Strip
end
