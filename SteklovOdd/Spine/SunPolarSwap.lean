import Spine.SunPolarCompare

/-! The sign of sin(x-θ) selects a half-circle. Both members of a
reflected pair undergo the same exchange, including their occupation
indicators. Ties leave both values in place. -/

namespace SteklovOdd

open Set Filter MeasureTheory

local notation "μ₀" => volume.restrict (Ico (0:ℝ) (2*Real.pi))
local notation "μ₊" => volume.restrict (Ioo (0:ℝ) Real.pi)

private noncomputable def sunSwapScore (θ : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sin (x-θ) * (p (2*θ-x) - p x)

noncomputable def sunSwap (θ : ℝ) (p f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < sunSwapScore θ p x then f (2*θ-x) else f x

variable {p f : ℝ → ℝ}

theorem sunSwap_measurable (θ : ℝ) (hp : Measurable p) (hf : Measurable f) :
    Measurable (sunSwap θ p f) := by
  have hm : Measurable (sunSwapScore θ p) :=
    (Real.continuous_sin.measurable.comp (measurable_id.sub measurable_const)).mul
      ((hp.comp (measurable_const.sub measurable_id)).sub hp)
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    (hf.comp (measurable_const.sub measurable_id)) hf

theorem sunSwap_periodic (θ : ℝ) (hp : Function.Periodic p (2*Real.pi))
    (hf : Function.Periodic f (2*Real.pi)) : Function.Periodic (sunSwap θ p f) (2*Real.pi) := by
  intro x
  have hr : 2*θ-(x+2*Real.pi) = 2*θ-x-2*Real.pi := by ring
  have he : sunSwapScore θ p (x+2*Real.pi) = sunSwapScore θ p x := by
    unfold sunSwapScore
    rw [hr, hp.sub_eq, hp x, show x+2*Real.pi-θ = x-θ+2*Real.pi by ring, Real.sin_add_two_pi]
  unfold sunSwap
  rw [he, hr, hf.sub_eq, hf x]

theorem sunSwap_point (θ : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    ∃ t, ∀ f : ℝ → ℝ, sunSwap θ p f x = f t := by
  by_cases h : 0 < sunSwapScore θ p x
  · exact ⟨2*θ-x, fun f => if_pos h⟩
  · exact ⟨x, fun f => if_neg h⟩

private theorem sunSwap_halves (θ : ℝ) (p f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) Real.pi) :
    sunSwap θ p f (x+θ) = (if p (x+θ) < p (-x+θ) then f (-x+θ) else f (x+θ)) ∧
    sunSwap θ p f (-x+θ) = (if p (x+θ) < p (-x+θ) then f (x+θ) else f (-x+θ)) := by
  have hr : 2*θ-(x+θ) = -x+θ := by ring
  have hl : 2*θ-(-x+θ) = x+θ := by ring
  have he : sunSwapScore θ p (-x+θ) = sunSwapScore θ p (x+θ) := by
    unfold sunSwapScore
    rw [hr, hl, add_sub_cancel_right, add_sub_cancel_right, Real.sin_neg]
    ring
  have h : 0 < sunSwapScore θ p (x+θ) ↔ p (x+θ) < p (-x+θ) := by
    unfold sunSwapScore
    rw [hr, add_sub_cancel_right, mul_pos_iff_of_pos_left
      (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2), sub_pos]
  simp only [sunSwap, he, h, hr, hl, and_self]

theorem sunSwap_integral (θ : ℝ) (hp : Function.Periodic p (2*Real.pi))
    (hf : Function.Periodic f (2*Real.pi)) (hi : Integrable f μ₀)
    (hj : Integrable (sunSwap θ p f) μ₀) :
    (∫ x, sunSwap θ p f x ∂μ₀) = ∫ x, f x ∂μ₀ := by
  rw [(sun_reflect_pair_period (sunSwap_periodic θ hp hf) hj θ).2,
    (sun_reflect_pair_period hf hi θ).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi))]
    with x hx
  obtain ⟨ha,hb⟩ := sunSwap_halves θ p f hx
  simp only [ha, hb]
  split <;> first | rfl | exact add_comm _ _

theorem sunSwap_memLp (θ : ℝ) (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 μ₀) :
    MemLp (sunSwap θ p p) 2 μ₀ := by
  have hp' : Function.Periodic (fun x => p x ^ 2) (2*Real.pi) := by
    intro x
    change p (x+2*Real.pi)^2 = p x ^ 2
    rw [hp x]
  have hi := hp'.intervalIntegrable₀ Real.two_pi_pos.ne'
    ((intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mpr hLp.integrable_sq)
    (2*θ) (2*θ-2*Real.pi)
  have hj := hi.comp_sub_left (2*θ)
  rw [sub_self, sub_sub_cancel] at hj
  have hh := (intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mp hj
  have hq := sunSwap_measurable θ hm hm
  apply (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr
  refine (hLp.integrable_sq.add hh).mono_nonneg
    ((continuous_pow 2).measurable.comp hq).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall ?_)
  intro x
  change sunSwap θ p p x ^ 2 ≤ p x ^ 2 + p (2*θ-x) ^ 2
  unfold sunSwap
  split
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

theorem sunSwap_sq_integral (θ : ℝ) (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 μ₀) :
    (∫ x, sunSwap θ p p x ^ 2 ∂μ₀) = ∫ x, p x ^ 2 ∂μ₀ := by
  have hp' : Function.Periodic (fun x => p x ^ 2) (2*Real.pi) := by
    intro x
    change p (x+2*Real.pi)^2 = p x ^ 2
    rw [hp x]
  have he : (fun x => sunSwap θ p p x ^ 2) = sunSwap θ p (fun x => p x ^ 2) := by
    funext x
    obtain ⟨t,ht⟩ := sunSwap_point θ p x
    rw [ht, ht]
  rw [he]
  apply sunSwap_integral θ hp hp' hLp.integrable_sq
  rw [← he]
  exact (sunSwap_memLp θ hm hp hLp).integrable_sq

theorem sunSwap_energy (θ : ℝ) (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 μ₀) :
    sunPolarEnergy (fun x => max (p (x+θ)) (p (-x+θ)))
      (fun x => min (p (x+θ)) (p (-x+θ))) =
    ∫ x, sunSwap θ p p x * (∫ y, sunK (x-y) * sunSwap θ p p y ∂μ₀) ∂μ₀ := by
  rw [← sun_polar_energy_eq (sunSwap_measurable θ hm hm) (sunSwap_periodic θ hp hp)
    (sunSwap_memLp θ hm hp hLp) θ]
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) Real.pi) :
      sunSwap θ p p (x+θ) = max (p (x+θ)) (p (-x+θ)) ∧
      sunSwap θ p p (-x+θ) = min (p (x+θ)) (p (-x+θ)) := by
    obtain ⟨ha,hb⟩ := sunSwap_halves θ p p hx
    rw [ha, hb]
    rcases lt_or_ge (p (x+θ)) (p (-x+θ)) with h | h
    · simp only [if_pos h, max_eq_right h.le, min_eq_left h.le, and_self]
    · simp only [if_neg h.not_gt, max_eq_left h, min_eq_right h, and_self]
  have hmem : ∀ᵐ x ∂μ₊, x ∈ Ioo (0:ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
  have hx : ∀ᵐ z ∂(μ₊).prod (μ₊), z.1 ∈ Ioo (0:ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae hmem
  have hy : ∀ᵐ z ∂(μ₊).prod (μ₊), z.2 ∈ Ioo (0:ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae hmem
  apply integral_congr_ae
  filter_upwards [hx, hy] with z h₁ h₂
  simp only [sunPolarPair, (he _ h₁).1, (he _ h₁).2, (he _ h₂).1, (he _ h₂).2]

#print axioms sunSwap_integral
#print axioms sunSwap_energy

end SteklovOdd
