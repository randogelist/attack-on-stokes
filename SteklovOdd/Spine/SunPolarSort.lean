import Spine.SunDualBound
import Spine.SunPolarSwap
import Spine.SunCentered

/-! Transport the occupied set together with the signed density. This
preserves the full prescribed measure even when the trace vanishes on
part of the occupied set. -/

namespace SteklovOdd

open Set Filter MeasureTheory

local notation "C₀" => Ico (0:ℝ) (2*Real.pi)
local notation "μ₀" => volume.restrict (C₀)

private theorem sun_polar_disk_bin (E : Set ℝ) (x : ℝ) :
    diskDensity E x = 0 ∨ diskDensity E x = 1 := by
  by_cases h : toIcoMod Real.two_pi_pos 0 x ∈ E <;> simp [diskDensity, h]

private theorem sun_polar_disk_int {E : Set ℝ} (hs : E ⊆ C₀) (hm : MeasurableSet E)
    (w : ℝ → ℝ) : (∫ x, diskDensity E x * w x ∂μ₀) = ∫ x in E, w x := by
  have H := diskDensity_mul_integral hs hm w
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at H
  exact H

private theorem sun_polar_occupied {α : ℝ} {E : Set ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hs : E ⊆ C₀) (hm : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2*Real.pi*α))
    (hc : Continuous g) (hg : Function.Periodic g (2*Real.pi)) (θ : ℝ) :
    ∃ D : Set ℝ, D ⊆ C₀ ∧ MeasurableSet D ∧ volume D = ENNReal.ofReal (2*Real.pi*α) ∧
      ∀ x ∈ C₀, x ∉ D →
        sunSwap θ (fun t => diskDensity E t * g t) (fun t => diskDensity E t * g t) x = 0 := by
  let p (x : ℝ) := diskDensity E x * g x
  let d := sunSwap θ p (diskDensity E)
  let D := (C₀) ∩ {x | d x = 1}
  have hp : Function.Periodic p (2*Real.pi) := (diskDensity_periodic E).mul hg
  have hpm : Measurable p := (sun_disk_measurable hm).mul hc.measurable
  have hd : Measurable d := sunSwap_measurable θ hpm (sun_disk_measurable hm)
  have hD : MeasurableSet D :=
    measurableSet_Ico.inter (measurableSet_eq_fun hd measurable_const)
  have hsub : D ⊆ C₀ := inter_subset_left
  have hbin (x : ℝ) : d x = 0 ∨ d x = 1 := by
    obtain ⟨t,ht⟩ := sunSwap_point θ p x
    unfold d
    rw [ht]
    exact sun_polar_disk_bin E t
  have hd' : EqOn d (D.indicator (fun _ => (1:ℝ))) (C₀) := by
    intro x hx
    by_cases h : d x = 1
    · rw [indicator_of_mem (show x ∈ D from ⟨hx,h⟩)]
      exact h
    · rw [indicator_of_notMem (show x ∉ D from fun h' => h h'.2)]
      exact (hbin x).resolve_right h
  have hi : Integrable d μ₀ := by
    refine (integrable_const (μ := μ₀) (1:ℝ)).mono_nonneg hd.aestronglyMeasurable
      (Eventually.of_forall ?_) (Eventually.of_forall ?_)
    · intro x
      change 0 ≤ d x
      rcases hbin x with h|h <;> rw [h] <;> norm_num
    · intro x
      change d x ≤ 1
      rcases hbin x with h|h <;> rw [h] <;> norm_num
  have he : (∫ x, d x ∂μ₀) = 2*Real.pi*α := by
    have H := diskDensity_integral hs hm hv hα
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at H
    exact (sunSwap_integral θ hp (diskDensity_periodic E)
      ((intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mp
        (diskDensity_integrable hm _ _)) hi).trans H
  rw [setIntegral_congr_fun measurableSet_Ico hd', setIntegral_indicator hD,
    inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul, mul_one] at he
  refine ⟨D, hsub, hD, ?_, ?_⟩
  · have hb : volume (C₀) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have hfin : volume D ≠ ⊤ := ((measure_mono hsub).trans_lt hb).ne
    rw [← he, ofReal_measureReal hfin]
  · intro x hx hn
    obtain ⟨t,ht⟩ := sunSwap_point θ p x
    have hn' : diskDensity E t ≠ 1 := fun ht' => hn ⟨hx, (ht (diskDensity E)).trans ht'⟩
    change sunSwap θ p p x = 0
    rw [ht]
    unfold p
    rw [(sun_polar_disk_bin E t).resolve_right hn', zero_mul]

private theorem sun_polar_restrict {D : Set ℝ} (hs : D ⊆ C₀) (hm : MeasurableSet D)
    {f : ℝ → ℝ} (hz : ∀ x ∈ C₀, x ∉ D → f x = 0) :
    (∫ x, f x ∂μ₀) = ∫ x in D, f x := by
  have he : EqOn f (D.indicator f) (C₀) := by
    intro x hx
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hz x hx h]
  rw [setIntegral_congr_fun measurableSet_Ico he, setIntegral_indicator hm,
    inter_eq_self_of_subset_right hs]

private theorem sun_polar_supported_bound {α k : ℝ} (hd : SunDualBound α k)
    {D : Set ℝ} (hs : D ⊆ C₀) (hm : MeasurableSet D)
    (hv : volume D = ENNReal.ofReal (2*Real.pi*α))
    {q : ℝ → ℝ} (hq : MemLp q 2 μ₀) (hz : ∀ x ∈ C₀, x ∉ D → q x = 0)
    (hmean : (∫ x, q x ∂μ₀) = 0) (hunit : (∫ x, q x ^ 2 ∂μ₀) = 1) :
    (∫ x, q x * (∫ y, sunK (x-y) * q y ∂μ₀) ∂μ₀) ≤ k := by
  rw [sun_polar_restrict hs hm hz] at hmean
  rw [sun_polar_restrict hs hm (f := fun x => q x ^ 2)
    (fun x hx hn => by simp [hz x hx hn])] at hunit
  have hinner (x : ℝ) : (∫ y, sunK (x-y) * q y ∂μ₀) = ∫ y in D, sunK (x-y) * q y :=
    sun_polar_restrict hs hm (f := fun y => sunK (x-y) * q y)
      (fun y hy hn => by simp [hz y hy hn])
  simp_rw [hinner]
  rw [sun_polar_restrict hs hm (f := fun x => q x * (∫ y in D, sunK (x-y) * q y))
    (fun x hx hn => by simp [hz x hx hn])]
  exact hd D hs hm hv q hq hmean hunit

theorem sun_polar_max_of_dual {α k c : ℝ} {E : Set ℝ} {g : ℝ → ℝ}
    (hd : SunDualBound α k) (hα : 0 < α) (hs : E ⊆ C₀) (hm : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2*Real.pi*α)) (h : SunCentered E k c g) :
    SunPolarMax (fun x => diskDensity E x * g x) := by
  let p (x : ℝ) := diskDensity E x * g x
  have hp : Function.Periodic p (2*Real.pi) := (diskDensity_periodic E).mul h.periodic
  have hpm : Measurable p := (sun_disk_measurable hm).mul h.continuous.measurable
  have hLp : MemLp p 2 μ₀ := sun_disk_memLp hm h.continuous
  have hi : IntegrableOn g E := h.continuous.integrableOn_Icc.mono_set
    (hs.trans Ico_subset_Icc_self)
  have hj : IntegrableOn (fun x => g x ^ 2) E :=
    (h.continuous.pow 2).integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self)
  have hmean : (∫ x, p x ∂μ₀) = 0 := (sun_polar_disk_int hs hm g).trans h.mean
  have hunit : (∫ x, p x ^ 2 ∂μ₀) = 1 := by
    have he (x : ℝ) : p x ^ 2 = diskDensity E x * g x ^ 2 := by
      unfold p
      rcases sun_polar_disk_bin E x with h'|h' <;> simp [h']
    simp_rw [he]
    exact (sun_polar_disk_int hs hm (fun x => g x ^ 2)).trans h.unit
  have henergy : (∫ x, p x * (∫ y, sunK (x-y) * p y ∂μ₀) ∂μ₀) = k := by
    have he (x : ℝ) : p x * (∫ y, sunK (x-y) * p y ∂μ₀) =
        diskDensity E x * (k * g x ^ 2 - c * g x) := by
      have hh : (∫ y, sunK (x-y) * p y ∂μ₀) = k * g x - c := by
        have H : k * g x = c + ∫ y, sunK (x-y) * p y ∂μ₀ := h.full hs hm x
        rw [H]
        ring
      rw [hh]
      unfold p
      ring
    simp_rw [he]
    rw [sun_polar_disk_int hs hm (fun x => k * g x ^ 2 - c * g x),
      integral_sub (hj.const_mul k) (hi.const_mul c), integral_const_mul, integral_const_mul,
      h.mean, h.unit, mul_zero, mul_one, sub_zero]
  change SunPolarMax p
  intro θ
  rw [sunSwap_energy θ hpm hp hLp, sun_polar_energy_eq hpm hp hLp θ, henergy]
  obtain ⟨D,hD,hme,hv',hz⟩ := sun_polar_occupied hα hs hm hv h.continuous h.periodic θ
  have hq := sunSwap_memLp θ hpm hp hLp
  exact sun_polar_supported_bound hd hD hme hv' hq hz
    ((sunSwap_integral θ hp hp (hLp.integrable one_le_two) (hq.integrable one_le_two)).trans hmean)
    ((sunSwap_sq_integral θ hpm hp hLp).trans hunit)

theorem SunCentered.axis_of_dual {α k c : ℝ} {E : Set ℝ} {g : ℝ → ℝ}
    (h : SunCentered E k c g) (hd : SunDualBound α k) (hα : 0 < α)
    (hs : E ⊆ C₀) (hm : MeasurableSet E) (hv : volume E = ENNReal.ofReal (2*Real.pi*α)) :
    ∃ β : ℝ, (∀ x, g (-x+β) = g (x+β)) ∧
      StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi) := by
  have hmax := sun_polar_max_of_dual hd hα hs hm hv h
  have hsign := sun_sign_of_polar ((sun_disk_measurable hm).mul h.continuous.measurable)
    ((diskDensity_periodic E).mul h.periodic) (sun_disk_memLp hm h.continuous) hmax
  exact sun_axis_of_order h.continuous h.periodic h.nonconstant (h.order hs hm hsign)

#print axioms sun_polar_max_of_dual
#print axioms SunCentered.axis_of_dual

end SteklovOdd
