import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Gamma
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Polynomials

/-!
# WX-05. The conductor and the shifted gamma product

The extra polynomial accounts for the reflected pole factors. A
nonzero normalization constant can also be included in this polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

theorem Controlled.conductor {Q : ℝ} (hq : 0 < Q) :
    Controlled (fun s => (Q : ℂ) ^ (s / 2)) := by
  refine ⟨|Real.log Q|, abs_nonneg _, fun s hs => ?_⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.div_ofNat_re, Real.rpow_def_of_pos hq]
  apply Real.exp_le_exp.mpr
  have hh : Real.log Q * (s.re / 2) ≤ |Real.log Q| * s.re :=
    mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
  exact hh.trans (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (by linarith))
    (outer_log hs))

theorem gammaR_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hn := inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
  have hd := (Complex.differentiable_Gammaℝ_inv s).inv hn
  change DifferentiableAt ℂ (fun z => ((Complex.Gammaℝ z)⁻¹)⁻¹) s at hd
  simpa only [inv_inv] using hd

structure GammaData where
  Q : ℝ
  positive : 0 < Q
  degree : ℕ
  μ : Fin degree → ℂ
  shifts : ∀ i, 0 ≤ (μ i).re
  extra : Polynomial ℂ
  no_root : ∀ s : ℂ, 0 < s.re → extra.eval s ≠ 0

namespace GammaData

variable (G : GammaData)

def factor (s : ℂ) : ℂ :=
  G.extra.eval s * ((G.Q : ℂ) ^ (s / 2) * ∏ i, Complex.Gammaℝ (s + G.μ i))

theorem shift_pos {s : ℂ} (hs : 0 < s.re) (i : Fin G.degree) :
    0 < (s + G.μ i).re := by
  rw [Complex.add_re]
  exact add_pos_of_pos_of_nonneg hs (G.shifts i)

theorem factor_ne (s : ℂ) (hs : 0 < s.re) : G.factor s ≠ 0 :=
  mul_ne_zero (G.no_root s hs)
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr G.positive.ne')))
      (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Complex.Gammaℝ_ne_zero_of_re_pos (G.shift_pos hs i)))

theorem factor_analytic : AnalyticOnNhd ℂ G.factor {s | 0 < s.re} := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ ho
  intro s hs
  have hq : DifferentiableAt ℂ (fun z : ℂ => (G.Q : ℂ) ^ (z / 2)) s :=
    (show DifferentiableAt ℂ (fun z : ℂ => z / 2) s by fun_prop).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr G.positive.ne'))
  have hg : DifferentiableAt ℂ (fun z => ∏ i, Complex.Gammaℝ (z + G.μ i)) s := by
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    exact (gammaR_diff (G.shift_pos hs i)).comp s
      (show DifferentiableAt ℂ (fun z => z + G.μ i) s by fun_prop)
  exact (G.extra.differentiableAt.mul (hq.mul hg)).differentiableWithinAt

theorem controlled : Controlled G.factor :=
  (Controlled.polynomial G.extra).mul ((Controlled.conductor G.positive).mul
    (Controlled.product Finset.univ (fun i z => Complex.Gammaℝ (z + G.μ i))
      (fun i _ => Controlled.gammaR _ (G.shifts i))))

end GammaData

variable {H : StripLFamily} {m : H.Object}

def EulerMatch.withGamma (A : EulerMatch H m) (G : GammaData) (D : Polynomial ℂ)
    (hp : ∀ s : ℂ, 1 < s.re → A.data.pole.eval s ≠ 0)
    (hr : ∀ s : ℂ, 0 < s.re → D.eval s = 0 → s.re = 1)
    (ho : ∀ s : ℂ, s.re = 1 → analyticOrderAt A.U s = analyticOrderAt (fun z => D.eval z) s) :
    RightData H m :=
  ⟨A, hp, G.factor, G.factor_analytic, G.factor_ne, D, hr, ho⟩

end Secondgen.Admission.OddURH.WX05

end
