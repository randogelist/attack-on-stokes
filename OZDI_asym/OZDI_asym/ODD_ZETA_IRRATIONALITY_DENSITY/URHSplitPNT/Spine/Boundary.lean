import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Boundary

/-!
# The one-sided Landau argument on a smaller right half-plane

Adapted from URHWX06Boundary and URHWX06RightZero. H remains analytic on
Re t > 3/2. Only the correction G loses domain. At a putative abscissa
b > c the existing rightBoundary needs G analytic just at b.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open Filter WX06
open scoped Topology ComplexOrder

private theorem smallerODE {H G : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2)))
    {b : ℝ} (hb : 3/2 ≤ b) (hg : AnalyticOnNhd ℂ G (rightOf b)) (h4 : H 4 ≠ 0)
    (ode : Set.EqOn (deriv H) (H * G) (rightOf b)) :
    ∀ t ∈ rightOf b, H t ≠ 0 := by
  intro t ht hz
  have hfinite : analyticOrderAt H t ≠ ⊤ :=
    fun h => h4 ((hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (rightConnected _) (show t ∈ rightOf (3/2) from hb.trans_lt ht)
      (analyticOrderAt_eq_top.mp h)) (show (4:ℂ) ∈ rightOf (3/2) by norm_num [rightOf]))
  have he : deriv H =ᶠ[𝓝 t] H * G := by
    filter_upwards [(rightOpen _).mem_nhds ht] with z hZ
    exact ode hZ
  have hle : analyticOrderAt H t ≤ analyticOrderAt (deriv H) t := by
    rw [analyticOrderAt_congr he, analyticOrderAt_mul (hh t (hb.trans_lt ht)) (hg t ht)]
    exact le_self_add
  have heq : analyticOrderAt (deriv H) t + 1 = analyticOrderAt H t := by
    simpa [hz] using (hh t (hb.trans_lt ht)).analyticOrderAt_deriv_add_one
  have hd : analyticOrderAt (deriv H) t ≠ ⊤ := by
    intro htop
    apply hfinite
    rw [← heq, htop]
    simp
  have hlt : analyticOrderAt (deriv H) t < analyticOrderAt H t := by
    rw [← heq]
    exact (ENat.lt_add_one_iff hd).2 le_rfl
  exact (not_lt_of_ge hle) hlt

variable {H G : ℂ → ℂ} {u : ℕ → ℂ} {b : ℝ}

private theorem slopeAt (hg : AnalyticOnNhd ℂ G (rightOf b))
    (h0 : u 0 = 0) (hb : 3/2 ≤ b) (hu : LSeries.abscissaOfAbsConv u ≤ ((b+1 : ℝ) : EReal)) :
    AnalyticOnNhd ℂ (positiveSlope G u) (rightOf b) := by
  intro t ht
  change b < t.re at ht
  have ha := (abel_at (t := t) h0 hu (by linarith) (by linarith)).2
  exact (hg t ht).sub
    ((analyticAt_id.sub (analyticAt_const (v := (1:ℂ)))).mul ha)

private theorem continueSlope
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2))) (hg : AnalyticOnNhd ℂ G (rightOf b))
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
    (hf.mul (slopeAt hg h0 hb hu)) (rightConnected b) hc germ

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

private theorem excludeBoundary
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2))) (hg : AnalyticAt ℂ G (b:ℂ))
    (h4 : H 4 ≠ 0) (h0 : u 0 = 0) (hp : 0 ≤ u) (hb : 3/2 < b)
    (hu : LSeries.abscissaOfAbsConv u = ((b+1 : ℝ) : EReal))
    (ode : Set.EqOn (deriv H) (H * positiveSlope G u) (rightOf b)) : False := by
  have hr : (b:ℂ) ∈ rightOf (3/2) := hb
  have hn : H b ≠ 0 := by
    apply rightBoundary (Q := fun t => (t-1) * abelTransform u t) hb hh h4 hg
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
    ((hg.sub ((hh.deriv _ hr).div (hh _ hr) hn)).sub (hd.mul ha)).div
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
theorem shifted_nonzero
    {c : ℝ} (hc : 3/2 ≤ c) (hc4 : c < 4)
    (hh : AnalyticOnNhd ℂ H (rightOf (3/2))) (hg : AnalyticOnNhd ℂ G (rightOf c))
    (h4 : H 4 ≠ 0) (h0 : u 0 = 0) (hp : 0 ≤ u)
    (hu : LSeries.abscissaOfAbsConv u < ((5 : ℝ) : EReal))
    (germ : deriv H =ᶠ[𝓝 (4:ℂ)] H * positiveSlope G u) :
    ∀ t ∈ rightOf c, H t ≠ 0 := by
  have bound : LSeries.abscissaOfAbsConv u ≤ ((c+1 : ℝ) : EReal) := by
    by_contra hlo
    have hlo' := lt_of_not_ge hlo
    let a := (LSeries.abscissaOfAbsConv u).toReal
    have ha : LSeries.abscissaOfAbsConv u = (a : EReal) :=
      (EReal.coe_toReal (hu.trans (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe _).trans hlo').ne').symm
    rw [ha] at hlo' hu
    have h1 := EReal.coe_lt_coe_iff.mp hlo'
    have h2 := EReal.coe_lt_coe_iff.mp hu
    have hca : c < a-1 := by linarith
    have hb : 3/2 < a-1 := hc.trans_lt hca
    have hg' : AnalyticOnNhd ℂ G (rightOf (a-1)) := fun z hz => hg z (hca.trans hz)
    have he : LSeries.abscissaOfAbsConv u = ((a-1+1 : ℝ) : EReal) := by
      rwa [sub_add_cancel]
    exact excludeBoundary hh (hg ((a-1 : ℝ):ℂ) hca) h4 h0 hp hb he
      (continueSlope hh hg' h0 hb.le (by linarith) he.le germ)
  exact smallerODE hh hc (slopeAt hg h0 hc bound) h4
    (continueSlope hh hg h0 hc hc4 bound germ)


end Secondgen.Admission.OddURH.SplitPNT

end
