import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.LSeries.Deriv

/-!
An accumulating set of product identities in the open convergence
half-plane suffices for the relative factor in O01. The Euler logarithms
give the two analytic functions there, independently of any continuation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O01

open Filter NumberField SplitPNT
open scoped Topology

theorem analytic_right_of_euler_log {c : ℕ → ℂ} {F : ℂ → ℂ}
    (h : WX03.EulerLog c F) :
    AnalyticOnNhd ℂ F {z : ℂ | 1 < z.re} := by
  have hb : LSeries.abscissaOfAbsConv c ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun x hx => (h.right x (by simpa only [Complex.ofReal_re] using hx)).1)
  intro s hs
  change 1 < s.re at hs
  have hnear : ∀ᶠ t : ℂ in 𝓝 s, 1 < t.re :=
    (Complex.continuous_re.tendsto s).eventually (lt_mem_nhds hs)
  have hl : AnalyticAt ℂ (LSeries c) s := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    exact hnear.mono (fun t ht =>
      (LSeries_hasDerivAt (s := t) (hb.trans_lt (EReal.coe_lt_coe_iff.mpr ht))).differentiableAt)
  refine hl.cexp'.congr ?_
  filter_upwards [hnear] with t ht
  exact (h.right t ht).2.symm

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem relative_right_of_samples (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q ({1}ᶜ : Set ℂ))
    {a : ℂ} (ha : 1 < a.re)
    (hit : ∃ᶠ s in 𝓝[≠] a, dedekindZeta L s = dedekindZeta K s * q s) :
    ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * q s := by
  have hL := analytic_right_of_euler_log (WX03.Descent.row_log L)
  have hK := analytic_right_of_euler_log (WX03.Descent.row_log K)
  have hg : AnalyticOnNhd ℂ (fun z => dedekindZeta K z * q z) {z : ℂ | 1 < z.re} := by
    intro z hz
    have hne : z ≠ 1 := by
      change 1 < z.re at hz
      intro he
      rw [he, Complex.one_re] at hz
      exact lt_irrefl _ hz
    exact (hK z hz).mul ((hq.analyticOnNhd isOpen_compl_singleton) z hne)
  have hc : IsPreconnected {z : ℂ | 1 < z.re} :=
    (convex_halfSpace_re_gt 1).isPreconnected
  intro s hs
  exact hL.eqOn_of_preconnected_of_frequently_eq hg hc
    (show a ∈ {z : ℂ | 1 < z.re} from ha) hit (show s ∈ {z : ℂ | 1 < z.re} from hs)

theorem punctured_of_samples (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q ({1}ᶜ : Set ℂ))
    {a : ℂ} (ha : 1 < a.re)
    (hit : ∃ᶠ s in 𝓝[≠] a, dedekindZeta L s = dedekindZeta K s * q s) :
    PuncturedFactor K L :=
  ⟨q, hq, relative_right_of_samples K L q hq ha hit⟩

#print axioms analytic_right_of_euler_log
#print axioms relative_right_of_samples
#print axioms punctured_of_samples

end Secondgen.Admission.OddURH.O01

end
