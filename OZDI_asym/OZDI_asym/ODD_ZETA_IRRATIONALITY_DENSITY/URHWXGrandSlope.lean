import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandOrder
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The full reading by a convergent prime-power sum

Differentiate the right-half-plane identity at the actual uncentered
anchor. The factor contributes its logarithmic derivative. The remaining
term is the negative of the Dirichlet series with coefficients log(n) a(n).
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter
open scoped Topology

namespace Completed

def samplePoint (j : ℕ) : ℂ := 3 + 2 * (j : ℂ)

theorem samplePoint_eq (j : ℕ) : 1/2 + (oddAnchor j : ℂ) = samplePoint j := by
  simp only [oddAnchor, samplePoint, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

theorem samplePoint_right (j : ℕ) : 1 < (samplePoint j).re := by
  norm_num [samplePoint] <;> linarith [Nat.cast_nonneg (α := ℝ) j]

variable {Z : ℂ → Prop} (A : Completed Z)

/-- A finite arithmetic approximation. No zero data enter this formula. -/
def finiteSlope (j X : ℕ) : ℝ :=
  (deriv A.factor (samplePoint j) / A.factor (samplePoint j) -
    ∑ n ∈ Finset.Icc 2 X, LSeries.term (LSeries.logMul A.coeff) (samplePoint j) n).re

def slope (j : ℕ) : ℝ :=
  (deriv A.factor (samplePoint j) / A.factor (samplePoint j) -
    LSeries (LSeries.logMul A.coeff) (samplePoint j)).re

theorem slope_limit (j : ℕ) : Tendsto (A.finiteSlope j) atTop (𝓝 (A.slope j)) := by
  have hs := LSeriesSummable_logMul_of_lt_re (A.abscissa (samplePoint_right j))
  have hs' : HasSum (LSeries.term (LSeries.logMul A.coeff) (samplePoint j))
      (LSeries (LSeries.logMul A.coeff) (samplePoint j)) := hs.LSeriesHasSum
  have h := tendsto_from_two hs' (by simp) (by simp [LSeries.logMul])
  exact (Complex.continuous_re.tendsto _).comp
    (h.const_sub (deriv A.factor (samplePoint j) / A.factor (samplePoint j)))

theorem product_slope {s : ℂ} (hs : 1 < s.re) :
    deriv A.value s / A.value s =
      deriv A.factor s / A.factor s - LSeries (LSeries.logMul A.coeff) s := by
  have he : A.value =ᶠ[𝓝 s] A.factor * (fun t => Complex.exp (LSeries A.coeff t)) := by
    filter_upwards [(Complex.continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with t ht
    exact A.right ht
  have hd := (A.factor_analytic hs).differentiableAt.hasDerivAt.mul
    (LSeries_hasDerivAt (A.abscissa hs)).cexp
  have hG := A.unit s hs
  have hL := Complex.exp_ne_zero (LSeries A.coeff s)
  rw [(hd.congr_of_eventuallyEq he).deriv, A.right hs]
  field_simp <;> ring

theorem centered_slope (z : ℂ) :
    deriv A.centered z / A.centered z = deriv A.value (1/2+z) / A.value (1/2+z) := by
  unfold centered
  rw [deriv_div_const, deriv_comp_const_add, div_div_div_cancel_right₀ A.at_three]

/-- Equality of the full sequences, before applying any zero expansion
or hypothesis about the selected statistic. -/
theorem full_eq : A.completion.full = A.slope := by
  funext j
  change (deriv A.centered (oddAnchor j : ℂ) / A.centered (oddAnchor j : ℂ)).re = _
  rw [A.centered_slope, samplePoint_eq, A.product_slope (samplePoint_right j), slope]

theorem finiteSlope_limit (j : ℕ) :
    Tendsto (A.finiteSlope j) atTop (𝓝 (A.completion.full j)) := by
  rw [A.full_eq]
  exact A.slope_limit j

end Completed

end Secondgen.Admission.OddURH.GrandReadout

end
