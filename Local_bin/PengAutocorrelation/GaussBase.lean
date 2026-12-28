import Certificate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Primitive estimates on a clipped interval. -/
noncomputable section
namespace Peng.Cert
open Real MeasureTheory

def bell (x : ℝ) := Real.exp (-(x^2))
def area (x : ℝ) := ∫ t in (0:ℝ)..x, bell t
def clip (x : ℝ) := max (-7) (min 7 x)
def eps : ℝ := 1/10^20

lemma area_deriv (x : ℝ) : HasDerivAt area (bell x) x := by
  have hc : Continuous bell := by unfold bell; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma G_exact {s : ℝ} (hs : 0 < s) (q : ℝ) :
    G s q = s * (area ((q+ell/2)/s) - area ((q-ell/2)/s)) / ell := by
  have hc : Continuous bell := by unfold bell; fun_prop
  unfold G area
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  rw [show (fun t => Real.exp (-((q+t)^2/s^2))) = (fun t => bell ((q+t)/s)) by
    funext t;rw [bell,div_pow]]
  rw [intervalIntegral.integral_comp_add_left (fun x => bell (x/s)),
    intervalIntegral.integral_comp_div bell hs.ne',smul_eq_mul,← sub_eq_add_neg]

lemma G_deriv (s q : ℝ) :
    HasDerivAt (G s) ((Real.exp (-((q+ell/2)^2/s^2)) -
      Real.exp (-((q-ell/2)^2/s^2))) / ell) q := by
  let f (t : ℝ) := Real.exp (-(t^2/s^2))
  let F (t : ℝ) := ∫ x in (0:ℝ)..t, f x
  have hc : Continuous f := by unfold f; fun_prop
  have hd (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : G s = fun x => (F (x+ell/2)-F (x-ell/2))/ell := by
    funext x
    unfold G F
    rw [intervalIntegral.integral_comp_add_left f,
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _),sub_eq_add_neg x]
  rw [he]
  have h1 := (hd (q+ell/2)).comp q ((hasDerivAt_id' q).add_const (ell/2))
  have h2 := (hd (q-ell/2)).comp q ((hasDerivAt_id' q).sub_const (ell/2))
  simpa only [Function.comp_def,mul_one] using (h1.fun_sub h2).div_const ell

def errorOK (f : ℝ → ℝ) (a b : ℝ) := |f b-f a| ≤ eps * (b-a)

lemma errorOK.trans {f : ℝ → ℝ} {a b c : ℝ}
    (h : errorOK f a b) (h' : errorOK f b c) : errorOK f a c := by
  unfold errorOK at *
  rw [show f c - f a = (f c-f b)+(f b-f a) by ring]
  exact (abs_add_le ..).trans (by linarith only [h,h'])

lemma errorOK.mvt (f g : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (g t) t)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Set.Ioo a b, |g t| ≤ eps) :
    errorOK f a b := by
  rcases hab.eq_or_lt with rfl|ha
  · simp [errorOK]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g ha hc.continuousOn (fun t _ => hd t)
  have hh := h t ht
  rw [he,abs_div,abs_of_pos (sub_pos.mpr ha)] at hh
  exact (div_le_iff₀ (sub_pos.mpr ha)).mp hh

end Peng.Cert
