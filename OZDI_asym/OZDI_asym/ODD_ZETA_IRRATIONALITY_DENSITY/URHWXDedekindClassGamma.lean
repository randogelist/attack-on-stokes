import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassBoundary
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# WX-02. Read the completion polynomial of the actual WX-01 lift

Remove the exponential and the gamma factors from the centered entire
function. The resulting identity is used on both sides of Re s = 1.
The standard itself is never evaluated at the possible pole.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter LanglandsAssembly TheEndOfRH
open scoped Topology

variable {f : ℂ → ℂ} {D : PoissonLelong.Datum}

def gammaProd (A : GammaData) (s : ℂ) : ℂ := ∏ k, Complex.Gammaℝ (s + A.shift k)

def exponential (A : GammaData) (s : ℂ) : ℂ := Complex.exp ((A.scale : ℂ) * (s - 1/2))

def shiftedPoly (A : GammaData) (s : ℂ) : ℂ := A.polynomial.eval (s - 1/2)

def cleared (W : ℂ → ℂ) (A : GammaData) (s : ℂ) : ℂ :=
  W (s - 1/2) * (gammaProd A s)⁻¹ / exponential A s

theorem gammaProd_ne_zero {A : GammaData} (h : ∀ i, 0 ≤ (A.shift i).re)
    {s : ℂ} (hs : 0 < s.re) : gammaProd A s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ => Complex.Gammaℝ_ne_zero_of_re_pos ?_
  rw [Complex.add_re]
  exact add_pos_of_pos_of_nonneg hs (h k)

theorem cleared_entire {W : ℂ → ℂ} (hw : Differentiable ℂ W) (A : GammaData) :
    Differentiable ℂ (cleared W A) := by
  have hd : Differentiable ℂ (fun s : ℂ => s - 1/2) := differentiable_id.sub_const _
  have he : Differentiable ℂ (exponential A) := (hd.const_mul (A.scale : ℂ)).cexp
  have hi : Differentiable ℂ (fun s => (gammaProd A s)⁻¹) := by
    simp only [gammaProd, ← Finset.prod_inv_distrib]
    refine Differentiable.fun_finsetProd fun k _ => ?_
    exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (A.shift k))
  exact ((hw.comp hd).mul hi).div he (fun _ => Complex.exp_ne_zero _)

theorem shiftedPoly_entire (A : GammaData) : Differentiable ℂ (shiftedPoly A) :=
  A.polynomial.differentiable.comp
    (show Differentiable ℂ (fun s : ℂ => s - 1/2) from differentiable_id.sub_const _)

theorem shiftedPoly_one (A : GammaData) :
    shiftedPoly A 1 = A.polynomial.eval (1/2) := by
  rw [shiftedPoly, show (1 : ℂ) - 1/2 = 1/2 by norm_num]

theorem shiftedPoly_deriv (A : GammaData) :
    deriv (shiftedPoly A) 1 = A.polynomial.derivative.eval (1/2) := by
  have hd : HasDerivAt (shiftedPoly A) (A.polynomial.derivative.eval (1 - 1/2)) 1 :=
    HasDerivAt.comp_sub_const (1 : ℂ) (1/2) (A.polynomial.hasDerivAt (1 - 1/2))
  rw [hd.deriv, show (1 : ℂ) - 1/2 = 1/2 by norm_num]

theorem cleared_ne_zero {W : ℂ → ℂ} {A : GammaData} (h : ∀ i, 0 ≤ (A.shift i).re)
    (hw : W (1/2) ≠ 0) : cleared W A 1 ≠ 0 := by
  have hz : W (1 - 1/2) ≠ 0 := by rwa [show (1 : ℂ) - 1/2 = 1/2 by norm_num]
  exact div_ne_zero (mul_ne_zero hz
    (inv_ne_zero (gammaProd_ne_zero h (s := 1) (by simp)))) (Complex.exp_ne_zero _)

/-- Start in the convergence half-plane supplied by the gamma expansion.
After clearing, both sides are analytic off the one exceptional point. -/
theorem cleared_identity (M : WX01.GammaLift f D) (hw : Differentiable ℂ D.F)
    (s : ℂ) (hs : s.re ≠ 1) :
    cleared D.F M.gamma s = shiftedPoly M.gamma s * M.standard s := by
  obtain ⟨p, hp, hol⟩ := M.continuation.regular
  obtain ⟨r, hr⟩ := M.expansion.right
  let R : ℝ := max 1 (r + 1/2)
  have hright (u : ℂ) (hu : R < u.re) :
      cleared D.F M.gamma u = shiftedPoly M.gamma u * M.standard u := by
    obtain ⟨hu1, hur⟩ := max_lt_iff.mp hu
    have hz : r < (u - 1/2).re := by
      rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
      linarith
    have hn := gammaProd_ne_zero M.shifts (zero_lt_one.trans hu1)
    have he : exponential M.gamma u ≠ 0 := Complex.exp_ne_zero _
    unfold cleared
    rw [hr _ hz, GammaData.factor, sub_add_cancel,
      M.continuation.right M.expansion.converges M.odd u hu1]
    change shiftedPoly M.gamma u * exponential M.gamma u * gammaProd M.gamma u *
      M.standard u * (gammaProd M.gamma u)⁻¹ / exponential M.gamma u =
        shiftedPoly M.gamma u * M.standard u
    rw [mul_right_comm (shiftedPoly M.gamma u * exponential M.gamma u) (gammaProd M.gamma u),
      mul_inv_cancel_right₀ hn, mul_right_comm (shiftedPoly M.gamma u), mul_div_cancel_right₀ _ he]
  obtain ⟨x, hx⟩ := exists_gt R
  have hx' : R < (x : ℂ).re := hx
  have hxp : (x : ℂ) ≠ p := by
    intro he
    rw [he, hp] at hx'
    exact (lt_irrefl _ (max_lt_iff.mp hx').1)
  have hc : IsPreconnected ({p}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) p).isPreconnected
  have ht : AnalyticOnNhd ℂ (cleared D.F M.gamma) ({p}ᶜ : Set ℂ) :=
    (cleared_entire hw M.gamma).differentiableOn.analyticOnNhd isOpen_compl_singleton
  have hb : AnalyticOnNhd ℂ (fun u => shiftedPoly M.gamma u * M.standard u) ({p}ᶜ : Set ℂ) :=
    ((shiftedPoly_entire M.gamma).differentiableOn.mul hol).analyticOnNhd isOpen_compl_singleton
  have heq : Set.EqOn (cleared D.F M.gamma)
      (fun u => shiftedPoly M.gamma u * M.standard u) ({p}ᶜ : Set ℂ) := by
    refine ht.eqOn_of_preconnected_of_eventuallyEq hb hc hxp ?_
    filter_upwards [(Complex.continuous_re.tendsto (x : ℂ)).eventually (Ioi_mem_nhds hx')]
      with u hu
    exact hright u hu
  exact heq (show s ≠ p from fun e => hs ((congrArg Complex.re e).trans hp))

def liftBoundary (M : WX01.FiniteGammaLift f D) (hw : Differentiable ℂ D.F) :
    Boundary M.standard where
  T := cleared D.F M.gamma
  B := shiftedPoly M.gamma
  cont := (cleared_entire hw M.gamma).continuous.continuousAt
  diff := shiftedPoly_entire M.gamma 1
  right := fun s hs => cleared_identity M.toGammaLift hw s hs.ne'
  strip := fun s hs => cleared_identity M.toGammaLift hw s hs.2.ne

/-- At a zero of the clearing polynomial the derivative is determined
by the residue. A redundant additional zero would force D.F(1/2) = 0. -/
theorem derivative_formula (M : WX01.FiniteGammaLift f D) (hw : Differentiable ℂ D.F)
    (hz : M.gamma.polynomial.eval (1/2) = 0) {c : ℂ}
    (hl : Tendsto (scaled M.standard) (𝓝[>] 1) (𝓝 c)) :
    cleared D.F M.gamma 1 = M.gamma.polynomial.derivative.eval (1/2) * c := by
  rw [← shiftedPoly_deriv]
  exact (liftBoundary M hw).first_order ((shiftedPoly_one M.gamma).trans hz) hl

#print axioms cleared_entire
#print axioms shiftedPoly_deriv
#print axioms cleared_ne_zero
#print axioms cleared_identity
#print axioms liftBoundary
#print axioms derivative_formula

end Secondgen.Admission.OddURH.WX02.ClassTest

end
