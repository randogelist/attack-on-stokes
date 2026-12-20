import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandLogSeries
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# From a pole-cleared Euler product to a centered Grand completion

Use the uncentered s coordinate and the Euler logarithm already used by
WX-03. The factor and prime-power coefficients are supplied separately.
The full product identifies them with the entire continuation to the
right of 1. This gives regularity of the factor there, a zero-free
half-plane and the normalization at 3.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter PoissonLelong
open scoped Topology

/-- Arithmetic data for one object. The factor includes the pole
polynomial, conductor and factors at infinity. The mark correspondence
uses the entire function after cancellation, including at former poles. -/
structure Completed (Z : ℂ → Prop) where
  value : ℂ → ℂ
  entire : Differentiable ℂ value
  factor : ℂ → ℂ
  unit : ∀ s : ℂ, 1 < s.re → factor s ≠ 0
  finitePart : ℂ → ℂ
  coeff : ℕ → ℂ
  support : ∀ n, coeff n ≠ 0 → IsPrimePow n
  expansion : WX03.EulerLog coeff finitePart
  product : ∀ s : ℂ, 1 < s.re → value s = factor s * finitePart s
  equation : ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s : ℂ, value (1 - star s) = ε * star (value s)
  marks : ∀ s : ℂ, Z s ↔ value s = 0

namespace Completed

variable {Z : ℂ → Prop} (A : Completed Z)

theorem right {s : ℂ} (hs : 1 < s.re) :
    A.value s = A.factor s * Complex.exp (LSeries A.coeff s) := by
  rw [A.product s hs, (A.expansion.right s hs).2]

theorem nonzero {s : ℂ} (hs : 1 < s.re) : A.value s ≠ 0 := by
  rw [A.right hs]
  exact mul_ne_zero (A.unit s hs) (Complex.exp_ne_zero _)

theorem at_three : A.value 3 ≠ 0 := A.nonzero (by norm_num)

theorem abscissa {s : ℂ} (hs : 1 < s.re) : LSeries.abscissaOfAbsConv A.coeff < s.re := by
  have hb : LSeries.abscissaOfAbsConv A.coeff ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun x hx => (A.expansion.right x (by simpa only [Complex.ofReal_re] using hx)).1)
  exact hb.trans_lt (EReal.coe_lt_coe_iff.mpr hs)

theorem factor_analytic {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ A.factor s := by
  have hnear : ∀ᶠ t : ℂ in 𝓝 s, 1 < t.re :=
    (Complex.continuous_re.tendsto s).eventually (lt_mem_nhds hs)
  have hl : AnalyticAt ℂ (LSeries A.coeff) s := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    exact hnear.mono (fun _ ht => (LSeries_hasDerivAt (A.abscissa ht)).differentiableAt)
  refine ((A.entire.analyticAt s).div hl.cexp' (Complex.exp_ne_zero _)).congr ?_
  filter_upwards [hnear] with t ht
  change A.value t / Complex.exp (LSeries A.coeff t) = A.factor t
  exact (div_eq_iff (Complex.exp_ne_zero _)).mpr (A.right ht)

def data : EulerData where
  factor := A.factor
  analytic := A.factor_analytic (by norm_num)
  nonzero := A.unit 3 (by norm_num)
  logCoeff := A.coeff
  support := A.support

def centered (z : ℂ) : ℂ := A.value (1/2 + z) / A.value 3

theorem centered_diff : Differentiable ℂ A.centered := by
  have hd : Differentiable ℂ (fun z : ℂ => 1/2 + z) := by fun_prop
  exact (A.entire.comp hd).div_const (A.value 3)

theorem centered_marks (s : ℂ) : Z s ↔ A.centered (center s) = 0 := by
  have he : (1/2 : ℂ) + center s = s := by
    apply Complex.ext <;> norm_num [center] <;> ring
  rw [A.marks, centered, he, div_eq_zero_iff, or_iff_left A.at_three]

theorem centered_strip (z : ℂ) (hz : A.centered z = 0) : z.re ≤ 1/2 := by
  by_contra! h
  have hs : 1 < (1/2 + z : ℂ).re := by
    norm_num
    linarith
  exact div_ne_zero (A.nonzero hs) A.at_three hz

/-- Dividing by the value at 3 changes the phase by its conjugate
divided by itself. Reflection still acts on the very same object. -/
theorem centered_equation : FunctionalEquation A.centered := by
  obtain ⟨ε, hε, he⟩ := A.equation
  refine ⟨ε * (star (A.value 3) / A.value 3), ?_, fun z => ?_⟩
  · rw [norm_mul, hε, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr A.at_three), one_mul]
  have hm : (1/2 : ℂ) + mirror z = 1 - star (1/2 + z) := by
    rw [mirror_eq, Complex.star_def]
    simp only [map_add, map_div₀, map_one, map_ofNat]
    ring
  have ha := A.at_three
  have hc : star (A.value 3) ≠ 0 := star_ne_zero.mpr ha
  rw [centered, centered, hm, he, star_div₀]
  field_simp <;> ring

def completion : Completion Z where
  H := A.centered
  entire := A.centered_diff
  normalized := by
    rw [centered, show (1/2 : ℂ) + 5/2 = 3 by norm_num, div_self A.at_three]
  fe := A.centered_equation
  marks := A.centered_marks
  strip := A.centered_strip

theorem shifted_value (w : ℂ) :
    A.completion.shifted w = A.value (3+w) / A.value 3 := by
  change A.value (1/2 + (5/2 + w)) / A.value 3 = _
  rw [show (1/2 : ℂ) + (5/2 + w) = 3 + w by ring]

theorem localEuler : LocalEuler A.completion A.data := by
  have hs : LSeriesSummable A.data.logCoeff (5/2) :=
    (A.expansion.right (5/2) (by norm_num)).1
  refine ⟨A.data.weight_summable hs, 1, one_pos, fun w hw => ?_⟩
  have hw' : 1 < (3+w).re := by
    have hw₁ := Complex.re_le_norm (-w)
    rw [Complex.neg_re, norm_neg] at hw₁
    norm_num
    linarith
  have h₃ : 1 < (3 : ℂ).re := by norm_num
  refine ⟨LSeries A.coeff (3+w) - LSeries A.coeff 3, A.data.block_limit
    (A.expansion.right _ hw').1 (A.expansion.right _ h₃).1, ?_⟩
  rw [A.shifted_value, A.right hw', A.right h₃, Complex.exp_sub]
  exact mul_div_mul_comm _ _ _ _

end Completed

end Secondgen.Admission.OddURH.GrandReadout

end
