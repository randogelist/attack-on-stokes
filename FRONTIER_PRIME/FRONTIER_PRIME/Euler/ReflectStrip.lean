import FRONTIER_PRIME.Expanded
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected

/-! Reflection from the critical line to the overlap of two half-planes,
followed by analytic continuation to the whole plane. -/

namespace FrontierPrime.Expanded
open Filter
open scoped Topology ComplexConjugate
set_option autoImplicit false

variable {H : ℂ → ℂ}

private theorem reflected_analytic_at (ha : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ H z)
    {z : ℂ} (hz : z.re < 1) : AnalyticAt ℂ (fun w : ℂ => H (1 - w)) z := by
  have hr : 0 < (1 - z).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr hz
  have hd : Differentiable ℂ (fun w : ℂ => 1 - w) := by fun_prop
  exact (ha (1 - z) hr).comp (hd.analyticAt z)

/-- Every punctured neighbourhood of the midpoint meets the critical line. -/
private theorem frequently_reflected (hline : ∀ z : ℂ, z.re = 1 / 2 → H (1 - z) = H z) :
    ∃ᶠ z in 𝓝[≠] ((1 : ℂ) / 2), H (1 - z) = H z := by
  let c : ℂ := 1 / 2
  suffices c ∈ closure ({z : ℂ | H (1 - z) = H z} \ {c}) from
    mem_closure_ne_iff_frequently_within.mp this
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  let w := c + ((ε / 2 : ℝ) : ℂ) * Complex.I
  have hw : w.re = 1 / 2 := by
    simp only [w, c, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hdist : dist c w = ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    unfold w
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (half_pos hε).le,
      Complex.norm_I, mul_one]
  have hne : w ≠ c := by
    intro he
    rw [he, dist_self] at hdist
    exact (half_pos hε).ne hdist
  exact ⟨w, ⟨hline w hw, hne⟩, hdist.trans_lt (half_lt_self hε)⟩

/-- The two analytic descriptions agree on the entire overlap. -/
theorem reflection_on_strip (ha : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ H z)
    (hline : ∀ z : ℂ, z.re = 1 / 2 → H (1 - z) = H z)
    (z : ℂ) (hz : 0 < z.re) (hz' : z.re < 1) : H (1 - z) = H z := by
  let U := {w : ℂ | 0 < w.re ∧ w.re < 1}
  have hc : Convex ℝ U :=
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap
  have h1 : AnalyticOnNhd ℂ (fun w : ℂ => H (1 - w)) U :=
    fun _ hw => reflected_analytic_at ha hw.2
  have h2 : AnalyticOnNhd ℂ H U := fun w hw => ha w hw.1
  have hm : (1 : ℂ) / 2 ∈ U := by
    change 0 < ((1 : ℂ) / 2).re ∧ ((1 : ℂ) / 2).re < 1
    norm_num [Complex.div_ofNat_re]
  have he := h1.eqOn_of_preconnected_of_frequently_eq h2 hc.isPreconnected hm
    (frequently_reflected hline)
  exact he (show z ∈ U from ⟨hz, hz'⟩)

/-- Critical-line reflection of a holomorphic right-half-plane function
is enough for a symmetric entire extension. -/
theorem reflect_strip (ha : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ H z)
    (hline : ∀ z : ℂ, z.re = 1 / 2 → H (1 - z) = H z) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z : ℂ, 0 < z.re → Q z = H z) ∧
      (∀ z : ℂ, Q (1 - z) = Q z) := by
  let Q : ℂ → ℂ := fun z => if 0 < z.re then H z else H (1 - z)
  have hpos (z : ℂ) (hz : 0 < z.re) : Q z = H z := if_pos hz
  have hleft (z : ℂ) (hz : z.re < 1) : Q z = H (1 - z) := by
    by_cases hp : 0 < z.re
    · exact (hpos z hp).trans (reflection_on_strip ha hline z hp hz).symm
    · exact if_neg hp
  refine ⟨Q, ?_, hpos, ?_⟩
  · intro z
    by_cases hz : 0 < z.re
    · have ho : IsOpen {w : ℂ | 0 < w.re} :=
        (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage Complex.continuous_re
      have he : H =ᶠ[𝓝 z] Q := by
        filter_upwards [ho.mem_nhds hz] with w hw
        exact (hpos w hw).symm
      exact ((ha z hz).congr he).differentiableAt
    · have hl : z.re < 1 := lt_of_le_of_lt (le_of_not_gt hz) zero_lt_one
      have ho : IsOpen {w : ℂ | w.re < 1} :=
        (isOpen_Iio : IsOpen (Set.Iio (1 : ℝ))).preimage Complex.continuous_re
      have he : (fun w : ℂ => H (1 - w)) =ᶠ[𝓝 z] Q := by
        filter_upwards [ho.mem_nhds hl] with w hw
        exact (hleft w hw).symm
      exact ((reflected_analytic_at ha hl).congr he).differentiableAt
  · intro z
    by_cases hz : 0 < z.re
    · have hl : (1 - z).re < 1 := by
        rw [Complex.sub_re, Complex.one_re]
        exact sub_lt_self _ hz
      rw [hleft (1 - z) hl, sub_sub_cancel, hpos z hz]
    · have hl : z.re < 1 := lt_of_le_of_lt (le_of_not_gt hz) zero_lt_one
      have hp : 0 < (1 - z).re := by
        rw [Complex.sub_re, Complex.one_re]
        exact sub_pos.mpr hl
      rw [hpos (1 - z) hp, hleft z hl]

/-- For a function commuting with conjugation, real values on the critical
line provide the required reflection identity. -/
theorem reflect_strip_of_real (ha : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ H z)
    (hconj : ∀ z : ℂ, 0 < z.re → H (conj z) = conj (H z))
    (hreal : ∀ z : ℂ, z.re = 1 / 2 → (H z).im = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z : ℂ, 0 < z.re → Q z = H z) ∧
      (∀ z : ℂ, Q (1 - z) = Q z) := by
  refine reflect_strip ha ?_
  intro z hz
  have he : 1 - z = conj z := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith only [hz]
    · rw [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
  rw [he, hconj z (by linarith only [hz])]
  exact Complex.conj_eq_iff_im.mpr (hreal z hz)

end FrontierPrime.Expanded
