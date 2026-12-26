import Spine.SunReflectOrder
import Spine.SunPolar
import Spine.SunOddTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A weak sign for the reflected density forces a strict comparison
or equality everywhere for the logarithmic potential. -/

namespace SteklovOdd

open Set Filter MeasureTheory

def SunReflectionSign (p : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ,
    (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 ≤ p (y+θ) - p (-y+θ)) ∨
    (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), p (y+θ) - p (-y+θ) ≤ 0)

private theorem sun_reflect_weight {x : ℝ} (hx : x ∈ Ioo (0:ℝ) Real.pi) :
    ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 < sunD x y := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
    ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
  exact sunD_pos hx.1 hx.2 hy.1 hy.2 hne.symm

theorem sun_order_of_difference {F : ℝ → ℝ} {Δ : ℝ → ℝ → ℝ} {k : ℝ}
    (hk : 0 < k)
    (hs : ∀ θ : ℝ, (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 ≤ Δ θ y) ∨
      (∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), Δ θ y ≤ 0))
    (hr : ∀ θ : ℝ, ∀ x ∈ Ioo (0:ℝ) Real.pi,
      IntegrableOn (fun y => sunD x y * Δ θ y) (Ioo (0:ℝ) Real.pi) ∧
      k * (F (x+θ) - F (-x+θ)) = ∫ y in Ioo (0:ℝ) Real.pi, sunD x y * Δ θ y) :
    SunReflectionOrder F := by
  intro θ
  let c := Real.pi / 2
  have hc : c ∈ Ioo (0:ℝ) Real.pi := ⟨Real.pi_div_two_pos, by unfold c; linarith [Real.pi_pos]⟩
  let g (x : ℝ) := k * (F (x+θ) - F (-x+θ))
  have orient (x : ℝ) (hx : x ∈ Ioo (0:ℝ) Real.pi) :
      (0 < g c ∧ 0 < g x) ∨ (g c = 0 ∧ g x = 0) ∨ (g c < 0 ∧ g x < 0) := by
    unfold g
    rw [(hr θ c hc).2, (hr θ x hx).2]
    rcases sunPolar_orientation (Δ := Δ θ) (w := sunD c) (v := sunD x)
        (hs θ) (sun_reflect_weight hc) (sun_reflect_weight hx)
        (hr θ c hc).1 (hr θ x hx).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr h)
  rcases lt_trichotomy (g c) 0 with hn | hz | hp
  · left
    intro x hx
    have H : g x < 0 := by
      rcases orient x hx with h | h | h
      · exact False.elim (hn.not_ge h.1.le)
      · exact False.elim (hn.ne h.1)
      · exact h.2
    exact lt_of_not_ge fun h => H.not_ge (mul_nonneg hk.le (sub_nonneg.mpr h))
  · right; left
    intro x hx
    have H : g x = 0 := by
      rcases orient x hx with h | h | h
      · exact False.elim (h.1.ne' hz)
      · exact h.2
      · exact False.elim (h.1.ne hz)
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hk.ne')
  · right; right
    intro x hx
    have H : 0 < g x := by
      rcases orient x hx with h | h | h
      · exact h.2
      · exact False.elim (hp.ne' h.1)
      · exact False.elim (hp.not_ge h.1.le)
    exact sub_pos.mp (pos_of_mul_pos_right H hk.le)

/-- Fold a translated period into the sum over its two reflected halves. -/
theorem sun_reflect_pair_period {w : ℝ → ℝ} (hp : Function.Periodic w (2*Real.pi))
    (hi : IntegrableOn w (Ico (0:ℝ) (2*Real.pi))) (θ : ℝ) :
    IntegrableOn (fun y => w (y+θ) + w (-y+θ)) (Ioo (0:ℝ) Real.pi) ∧
    (∫ y in Ico (0:ℝ) (2*Real.pi), w y) =
      ∫ y in Ioo (0:ℝ) Real.pi, w (y+θ) + w (-y+θ) := by
  let f (y : ℝ) := w (y+θ)
  have hf (a b : ℝ) : IntervalIntegrable f volume a b := by
    have hw := hp.intervalIntegrable₀ Real.two_pi_pos.ne'
      ((intervalIntegrable_iff_integrableOn_Ico_of_le Real.two_pi_pos.le).mpr hi)
      (a+θ) (b+θ)
    simpa only [add_sub_cancel_right] using hw.comp_add_right θ
  have hn : IntervalIntegrable (fun y => f (-y)) volume 0 Real.pi := by
    simpa only [zero_sub, neg_neg, neg_zero] using (hf 0 (-Real.pi)).comp_sub_left 0
  have ht : (∫ y in Ico (0:ℝ) (2*Real.pi), w y) = ∫ y in -Real.pi..Real.pi, f y := by
    unfold f
    rw [intervalIntegral.integral_comp_add_right w,
      show Real.pi+θ = -Real.pi+θ + 2*Real.pi by ring,
      hp.intervalIntegral_add_eq (-Real.pi+θ) 0, zero_add,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
    ((hf 0 Real.pi).add hn), ?_⟩
  rw [ht, ← intervalIntegral.integral_add_adjacent_intervals (hf (-Real.pi) 0) (hf 0 Real.pi)]
  change _ = ∫ y in Ioo (0:ℝ) Real.pi, f y + f (-y)
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_add (hf 0 Real.pi) hn, intervalIntegral.integral_comp_neg f,
    neg_zero, add_comm]

theorem sunK_periodic_reflect : Function.Periodic sunK (2*Real.pi) := by
  intro t
  unfold sunK
  rw [show (t+2*Real.pi)/2 = t/2+Real.pi by ring, Real.sin_add_pi, abs_neg]

theorem sun_reflect_log_difference {p F : ℝ → ℝ} {k c : ℝ}
    (hp : Function.Periodic p (2*Real.pi))
    (hi : ∀ t, IntegrableOn (fun y => sunK (t-y) * p y) (Ico (0:ℝ) (2*Real.pi)))
    (he : ∀ t, k * F t = c + ∫ y in Ico (0:ℝ) (2*Real.pi), sunK (t-y) * p y)
    (θ : ℝ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) Real.pi) :
    IntegrableOn (fun y => sunD x y * (p (y+θ) - p (-y+θ))) (Ioo (0:ℝ) Real.pi) ∧
    k * (F (x+θ) - F (-x+θ)) =
      ∫ y in Ioo (0:ℝ) Real.pi, sunD x y * (p (y+θ) - p (-y+θ)) := by
  let w (y : ℝ) := sunK ((x+θ)-y) * p y - sunK ((-x+θ)-y) * p y
  have hw : Function.Periodic w (2*Real.pi) := by
    intro y
    unfold w
    rw [show x+θ-(y+2*Real.pi) = x+θ-y-2*Real.pi by ring,
      show -x+θ-(y+2*Real.pi) = -x+θ-y-2*Real.pi by ring,
      sunK_periodic_reflect.sub_eq, sunK_periodic_reflect.sub_eq, hp y]
  have hiw : IntegrableOn w (Ico (0:ℝ) (2*Real.pi)) := (hi (x+θ)).sub (hi (-x+θ))
  obtain ⟨hi', he'⟩ := sun_reflect_pair_period hw hiw θ
  have ha : (fun y => w (y+θ) + w (-y+θ)) =ᵐ[volume.restrict (Ioo (0:ℝ) Real.pi)]
      (fun y => sunD x y * (p (y+θ) - p (-y+θ))) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
      ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
    unfold w
    rw [show x+θ-(y+θ) = x-y by ring, show -x+θ-(y+θ) = -(x+y) by ring,
      show x+θ-(-y+θ) = x+y by ring, show -x+θ-(-y+θ) = -(x-y) by ring,
      sunK_neg, sunK_neg, ← sunK_sub_add hx hy hne.symm]
    ring
  refine ⟨Integrable.congr hi' ha, ?_⟩
  rw [mul_sub, he, he, ← integral_congr_ae ha, ← he']
  unfold w
  rw [integral_sub (hi (x+θ)) (hi (-x+θ))]
  ring

theorem sun_order_of_log {p F : ℝ → ℝ} {k c : ℝ} (hk : 0 < k)
    (hp : Function.Periodic p (2*Real.pi)) (hs : SunReflectionSign p)
    (hi : ∀ t, IntegrableOn (fun y => sunK (t-y) * p y) (Ico (0:ℝ) (2*Real.pi)))
    (he : ∀ t, k * F t = c + ∫ y in Ico (0:ℝ) (2*Real.pi), sunK (t-y) * p y) :
    SunReflectionOrder F :=
  sun_order_of_difference (Δ := fun θ y => p (y+θ) - p (-y+θ)) hk hs
    (sun_reflect_log_difference hp hi he)

#print axioms sun_order_of_difference
#print axioms sun_reflect_log_difference
#print axioms sun_order_of_log

end SteklovOdd
