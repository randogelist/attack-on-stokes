import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Landau
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06RightZero
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Shift

/-!
# WX-06. Positivity at the putative first obstruction

Write t = s+1. A real zero would give a positive order, while the
positive prefix enters the logarithmic derivative with a negative sign.
Once the zero is excluded, the shifted series extends through its own
abscissa, contradicting the nonnegative-series theorem.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter
open scoped Topology ComplexOrder

variable {H G : ℂ → ℂ} {u : ℕ → ℂ} {b : ℝ}

def positiveSlope (G : ℂ → ℂ) (u : ℕ → ℂ) (t : ℂ) : ℂ :=
  G t - (t-1) * abelTransform u t

theorem positiveSlope_analytic (hg : AnalyticOnNhd ℂ G (rightOf (3/2)))
    (h0 : u 0 = 0) (hb : 3/2 ≤ b) (hu : LSeries.abscissaOfAbsConv u ≤ ((b+1 : ℝ) : EReal)) :
    AnalyticOnNhd ℂ (positiveSlope G u) (rightOf b) := by
  intro t ht
  change b < t.re at ht
  have ha := (abel_at (t := t) h0 hu (by linarith) (by linarith)).2
  exact (hg t (hb.trans_lt ht)).sub
    ((analyticAt_id.sub (analyticAt_const (v := (1:ℂ)))).mul ha)

theorem continue_positive_ode
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2))) (hg : AnalyticOnNhd ℂ G (rightOf (3/2)))
    (h0 : u 0 = 0) (hb : 3/2 ≤ b) (hb4 : b < 4)
    (hu : LSeries.abscissaOfAbsConv u ≤ ((b+1 : ℝ) : EReal))
    (germ : deriv H =ᶠ[𝓝 (4:ℂ)] H * positiveSlope G u) :
    Set.EqOn (deriv H) (H * positiveSlope G u) (rightOf b) := by
  have hf : AnalyticOnNhd ℂ H (rightOf b) := fun z hz => hh z (hb.trans_lt hz)
  have hc : (4:ℂ) ∈ rightOf b := by
    change b < (4:ℂ).re
    rw [show (4:ℂ).re = 4 by norm_num]
    exact hb4
  exact hf.deriv.eqOn_of_preconnected_of_eventuallyEq
    (hf.mul (positiveSlope_analytic hg h0 hb hu)) (rightConnected b) hc germ

private def through (H G : ℂ → ℂ) (u : ℕ → ℂ) (t : ℂ) : ℂ :=
  (G t - deriv H t / H t - (t-1) * shiftTail u t) / ((t-1)*t)

private theorem shift_ne {t : ℂ} (ht : 3/2 < t.re) : t-1 ≠ 0 ∧ t ≠ 0 := by
  constructor
  · intro h
    rw [sub_eq_zero.mp h, Complex.one_re] at ht
    norm_num at ht
  · intro h
    rw [h, Complex.zero_re] at ht
    norm_num at ht

private theorem through_eq (h0 : u 0 = 0) (hb : 3/2 < b)
    (hu : LSeries.abscissaOfAbsConv u ≤ ((b+1 : ℝ) : EReal))
    (ode : Set.EqOn (deriv H) (H * positiveSlope G u) (rightOf b))
    {t : ℂ} (ht : b < t.re) (hn : H t ≠ 0) :
    through H G u t = LSeries u (t+1) := by
  obtain ⟨h1, h2⟩ := shift_ne (hb.trans ht)
  have he : deriv H t / H t = positiveSlope G u t := by
    apply (div_eq_iff hn).mpr
    rw [ode (show t ∈ rightOf b from ht), Pi.mul_apply, mul_comm]
  rw [through, he, positiveSlope, abel_shift (t := t) h0 hu (by linarith) (by linarith)]
  apply (div_eq_iff (mul_ne_zero h1 h2)).mpr
  ring

theorem exclude_positive_boundary
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2))) (hg : AnalyticOnNhd ℂ G (rightOf (3/2)))
    (h4 : H 4 ≠ 0) (h0 : u 0 = 0) (hp : 0 ≤ u) (hb : 3/2 < b)
    (hu : LSeries.abscissaOfAbsConv u = ((b+1 : ℝ) : EReal))
    (ode : Set.EqOn (deriv H) (H * positiveSlope G u) (rightOf b)) : False := by
  have hr : (b:ℂ) ∈ rightOf (3/2) := hb
  have hn : H b ≠ 0 := by
    apply rightBoundary (Q := fun t => (t-1) * abelTransform u t) hb hh h4 (hg _ hr)
    · intro x hx
      simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
        Complex.sub_im, Complex.ofReal_im, Complex.one_im, sub_self, zero_mul, sub_zero]
      exact mul_nonneg (by linarith) (abel_nonneg (x := x) h0 hp (by linarith))
    · intro x hx
      exact ode (show (x:ℂ) ∈ rightOf b from hx)
  obtain ⟨h1, h2⟩ := shift_ne (t := (b:ℂ)) hb
  have hd : AnalyticAt ℂ (fun t : ℂ => t-1) b :=
    analyticAt_id.sub (analyticAt_const (v := (1:ℂ)))
  have hr' : 3/2 < (b:ℂ).re := hb
  have ha := (shift_at (t := (b:ℂ)) h0 hu.le (by linarith)
    (by rw [Complex.ofReal_re]; linarith)).2
  have he : AnalyticAt ℂ (through H G u) b :=
    (((hg _ hr).sub ((hh.deriv _ hr).div (hh _ hr) hn)).sub (hd.mul ha)).div
      (hd.mul analyticAt_id) (mul_ne_zero h1 h2)
  let c : ℂ := ↑(b+1 : ℝ)
  have hc : c - 1 = (b:ℂ) := by simp [c]
  have hc' : AnalyticAt ℂ (fun z : ℂ => z-1) c :=
    analyticAt_id.sub (analyticAt_const (v := (1:ℂ)))
  apply landau (g := fun z => through H G u (z-1)) hp hu
  · have he' : AnalyticAt ℂ (through H G u) (c-1) := hc.symm ▸ he
    exact he'.comp (f := fun z : ℂ => z-1) hc'
  have ht : Tendsto (fun z : ℂ => z-1) (𝓝 c) (𝓝 (b:ℂ)) := by
    rw [← hc]
    exact hc'.continuousAt.tendsto
  filter_upwards [ht.eventually ((hh _ hr).continuousAt.eventually_ne hn)] with z hz
  intro hz'
  have hz'' : b < (z-1).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  simpa only [sub_add_cancel] using through_eq h0 hb hu.le ode hz'' hz

/-- An initial germ and any abscissa bound strictly below 5 suffice. -/
theorem positive_ode_nonzero
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2))) (hg : AnalyticOnNhd ℂ G (rightOf (3/2)))
    (h4 : H 4 ≠ 0) (h0 : u 0 = 0) (hp : 0 ≤ u)
    (hu : LSeries.abscissaOfAbsConv u < ((5 : ℝ) : EReal))
    (germ : deriv H =ᶠ[𝓝 (4:ℂ)] H * positiveSlope G u) :
    ∀ t ∈ rightOf (3/2), H t ≠ 0 := by
  have bound : LSeries.abscissaOfAbsConv u ≤ ((3/2+1 : ℝ) : EReal) := by
    by_contra hlo
    have hlo' := lt_of_not_ge hlo
    let a := (LSeries.abscissaOfAbsConv u).toReal
    have ha : LSeries.abscissaOfAbsConv u = (a : EReal) :=
      (EReal.coe_toReal (hu.trans (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe _).trans hlo').ne').symm
    rw [ha] at hlo' hu
    have h1 := EReal.coe_lt_coe_iff.mp hlo'
    have h2 := EReal.coe_lt_coe_iff.mp hu
    have hb : 3/2 < a-1 := by linarith
    have he : LSeries.abscissaOfAbsConv u = ((a-1+1 : ℝ) : EReal) := by
      rwa [sub_add_cancel]
    exact exclude_positive_boundary hh hg h4 h0 hp hb he
      (continue_positive_ode hh hg h0 hb.le (by linarith) he.le germ)
  exact rightODE_zeroFree hh (positiveSlope_analytic hg h0 le_rfl bound) h4
    (continue_positive_ode hh hg h0 le_rfl (by norm_num) bound germ)

#print axioms shift_ne
#print axioms through_eq

end Secondgen.Admission.OddURH.WX06

end
