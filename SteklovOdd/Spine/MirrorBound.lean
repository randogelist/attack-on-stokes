import Spine.AngularPositive
import Spine.AngularTotal
import Spine.AngularTransport
import Spine.EmptySector
import Spine.ProfileBounds
import Spine.SectorPartition

/-! Reduction to an explicit normalized inequality on the reflected circle. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- Only positive fractions enter. The full fraction uses F(1) = 1.
The reflected energy budget is twice the original sector energy. -/
def MirrorInequality (Γ : Set ℝ) : Prop :=
  ∀ (p : TrigPoly) (a b t : ℝ), a < b → b < a + 2 * Real.pi → t ∈ Set.Ioc (0 : ℝ) 1 →
    (∫ y in -Real.pi..Real.pi, diskDensity Γ (mirrorArg a b y)) = 2 * Real.pi * t →
    (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * trigEval p (mirrorArg a b y)) = 0 →
    (∫ y in -Real.pi..Real.pi,
      diskDensity Γ (mirrorArg a b y) * (trigEval p (mirrorArg a b y)) ^ 2) ≤
      oddCosRecip t * (2 * ∫ x in a..b, angularEnergy p x)

theorem mirrorArg_even (a b y : ℝ) : mirrorArg a b (-y) = mirrorArg a b y := by
  rw [mirrorArg, abs_neg, mirrorArg]

theorem mirror_scale {L F E : ℝ} (hL : 0 < L) :
    2 * Real.pi / L * (L * F / Real.pi * E) = F * (2 * E) := by
  have he : 2 * Real.pi / L * L = 2 * Real.pi := div_mul_cancel₀ _ hL.ne'
  rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, he, mul_right_comm 2 Real.pi F,
    mul_div_cancel_right₀ _ Real.pi_pos.ne']
  ring

/-- The nonlocal properties of the energy density are theorems. The
positive-fraction estimate is the only input on the reflected circle. -/
theorem reflectedBound_of_mirror {Γ : Set ℝ} (hm : MeasurableSet Γ)
    (h : MirrorInequality Γ) (p : TrigPoly) :
    ReflectedBound (diskDensity Γ) oddCosRecip p := by
  refine ⟨angularEnergy p, (continuous_angularEnergy p).intervalIntegrable,
    angularEnergy_periodic p, angularEnergy_nonneg p, angularEnergy_total p, ?_⟩
  intro a b t hab hlen ht hmass hmean
  rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← ht0, mul_zero] at hmass
    rw [← ht0, oddCosRecip_zero, mul_zero, zero_div, zero_mul]
    exact emptySector_mass_le hm p hab hmass
  have hL := sub_pos.mpr hab
  have hm' := integral_mirrorArg hab (diskDensity Γ) (diskDensity_integrable hm)
  rw [hmass, ← mul_assoc, div_mul_cancel₀ _ hL.ne'] at hm'
  have hz := integral_mirrorArg hab (fun x => diskDensity Γ x * trigEval p x)
    (trialColumn_integrable (diskDensity_integrable hm) p)
  rw [hmean, mul_zero] at hz
  have hs := h p a b t hab hlen ⟨ht0, ht.2⟩ hm' hz
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hi := integral_mirrorArg hab (fun x => diskDensity Γ x * (trigEval p x) ^ 2)
    (diskDensity_mul_integrable hm hg)
  refine le_of_mul_le_mul_left ?_ (div_pos Real.two_pi_pos hL)
  rw [mirror_scale hL, ← hi]
  exact hs

end SteklovOdd
