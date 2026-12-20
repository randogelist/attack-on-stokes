import FRONTIER_PRIME.Expanded
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Agreement with the completed Dirichlet series on a real ray suffices.
Multiplication by reciprocal Gamma factors lets us compare analytic functions
on the full punctured plane. -/

namespace FrontierPrime.Expanded
open TheEndOfRH
set_option autoImplicit false

private theorem agreement_off_one {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : DifferentiableOn ℂ g ({1} : Set ℂ)ᶜ)
    (he : ∀ x : ℝ, 2 ≤ x → f x = g x) :
    Set.EqOn f g ({1} : Set ℂ)ᶜ := by
  have hrank : 1 < Module.rank ℝ ℂ :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)
  have hc := (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
  have h2 : ((2 : ℝ) : ℂ) ∈ ({1} : Set ℂ)ᶜ :=
    Complex.ofReal_ne_one.mpr (by norm_num)
  have haf : AnalyticOnNhd ℂ f ({1} : Set ℂ)ᶜ := fun z _ => hf.analyticAt z
  refine haf.eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd isOpen_compl_singleton) hc h2 ?_
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  let x : ℝ := 2 + ε / 2
  have hx : 2 < x := by dsimp [x]; linarith
  have hne : (x : ℂ) ≠ ((2 : ℝ) : ℂ) := fun h => hx.ne' (Complex.ofReal_injective h)
  refine ⟨(x : ℂ), ⟨he x hx.le, hne⟩, ?_⟩
  rw [Complex.isometry_ofReal.dist_eq, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hx)]
  dsimp [x]
  linarith

theorem completion_of_real_agreement {K : Type} [Field K] [NumberField K]
    (F : DedekindContinuation K) {r c : ℕ} {δ : ℝ} {Q : ℂ → ℂ}
    (hd : Differentiable ℂ Q)
    (hr : ∀ x : ℝ, 2 ≤ x → Q x = completed r c δ (NumberField.dedekindZeta K) x) :
    ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z = completed r c δ F.value z := by
  let a := (δ : ℂ) / 2 - (r : ℂ) / 2 * (Real.log Real.pi : ℂ) -
    (c : ℂ) * (Real.log (2 * Real.pi) : ℂ)
  let P := fun z : ℂ => z * (z - 1) * Complex.exp (z * a)
  let W := fun z : ℂ =>
    ((Complex.Gamma (z / 2))⁻¹) ^ r * ((Complex.Gamma z)⁻¹) ^ c
  have hP : Differentiable ℂ P := by unfold P; fun_prop
  have hhalf : Differentiable ℂ (fun z : ℂ => (Complex.Gamma (z / 2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const (2 : ℂ))
  have hW : Differentiable ℂ W :=
    (hhalf.pow r).mul (Complex.differentiable_one_div_Gamma.pow c)
  have hcancel (z : ℂ) (hz : 0 < z.re) :
      Q z * W z = P z * F.value z ↔ Q z = completed r c δ F.value z := by
    have hh : 0 < (z / 2).re := by
      rw [Complex.div_ofNat_re]
      exact div_pos hz two_pos
    have hn := mul_ne_zero (pow_ne_zero r (Complex.Gamma_ne_zero_of_re_pos hh))
      (pow_ne_zero c (Complex.Gamma_ne_zero_of_re_pos hz))
    have hm : P z * F.value z * (Complex.Gamma (z / 2) ^ r * Complex.Gamma z ^ c) =
        completed r c δ F.value z := by
      change _ = P z * Complex.Gamma (z / 2) ^ r * Complex.Gamma z ^ c * F.value z
      ring
    unfold W
    rw [inv_pow, inv_pow, ← mul_inv, ← div_eq_mul_inv, div_eq_iff hn, hm]
  have ha : Set.EqOn (fun z => Q z * W z) (fun z => P z * F.value z) ({1} : Set ℂ)ᶜ := by
    refine agreement_off_one (hd.mul hW) (hP.differentiableOn.mul F.holomorphic) ?_
    intro x hx
    have hx1 : 1 < (x : ℂ).re := by rw [Complex.ofReal_re]; linarith
    apply (hcancel (x : ℂ) (zero_lt_one.trans hx1)).mpr
    rw [hr x hx]
    unfold completed
    rw [F.euler_agreement (x : ℂ) hx1]
  intro z hz hne
  exact (hcancel z hz).mp (ha (show z ∈ ({1} : Set ℂ)ᶜ from hne))

end FrontierPrime.Expanded
