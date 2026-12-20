import CXFourthConverse.Analytic.Spine.Kernel

/-! The truncated vertical integral as a difference of two Perron integrals. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

def vertical (x T : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
    let s : ℂ := 2 + t * Complex.I;
    -(deriv riemannZeta s / riemannZeta s) * (x : ℂ) ^ (s + 1) / s / (s + 1))

private def psiCoeff (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private def shiftedCoeff (n : ℕ) : ℂ := (n : ℂ) * psiCoeff n

/-- Shifting the vertical line offsets the extra factor of n in the coefficient. -/
private theorem shifted_terms (s : ℂ) :
    LSeries.term shiftedCoeff (s + 1) = LSeries.term psiCoeff s := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, shiftedCoeff,
    Complex.cpow_add _ _ hn', Complex.cpow_one]
  field_simp <;> ring

private theorem shifted_summable {s : ℂ} (h : LSeriesSummable psiCoeff s) :
    LSeriesSummable shiftedCoeff (s + 1) := by
  rw [LSeriesSummable, shifted_terms]
  exact h

private theorem shifted_series (s : ℂ) :
    LSeries shiftedCoeff (s + 1) = LSeries psiCoeff s := by
  unfold LSeries
  rw [shifted_terms]

private def vLine (c t : ℝ) : ℂ := (c : ℂ) + t * Complex.I

private def perronTerm (a : ℕ → ℂ) (x c t : ℝ) : ℂ :=
  LSeries a (vLine c t) * (x : ℂ) ^ (vLine c t) / vLine c t

private theorem perronTerm_continuous {a : ℕ → ℂ} {s : ℂ} {x c : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hs : LSeriesSummable a s) (hsc : s.re < c) :
    Continuous (perronTerm a x c) := by
  have hline : Continuous (vLine c) := by unfold vLine; fun_prop
  have hne : ∀ t : ℝ, vLine c t ≠ 0 :=
    fun t => GlobalTheory.PerronKernel.ne_zero_of_re (t := t) hc.ne'
  have hL : Continuous (fun t : ℝ => LSeries a (vLine c t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hlt : LSeries.abscissaOfAbsConv a < (vLine c t).re := by
      refine hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
      simpa [vLine] using hsc
    exact (LSeries_hasDerivAt hlt).continuousAt.comp' (f := vLine c) (x := t)
      hline.continuousAt
  have hp : Continuous (fun t : ℝ => (x : ℂ) ^ (vLine c t)) :=
    hline.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  exact (hL.mul hp).div hline hne

private theorem perron_fraction (x s a : ℂ) (hx : x ≠ 0) (hs : s ≠ 0)
    (hs' : s + 1 ≠ 0) :
    x * (a * x ^ s / s) - a * x ^ (s + 1) / (s + 1) =
      a * x ^ (s + 1) / s / (s + 1) := by
  rw [Complex.cpow_add _ _ hx, Complex.cpow_one]
  field_simp <;> ring

private theorem perron_difference (x t : ℝ) (hx : 0 < x) :
    (x : ℂ) * perronTerm psiCoeff x 2 t - perronTerm shiftedCoeff x 3 t =
      let s : ℂ := 2 + t * Complex.I;
      -(deriv riemannZeta s / riemannZeta s) * (x : ℂ) ^ (s + 1) / s / (s + 1) := by
  have h2 : vLine 2 t = 2 + t * Complex.I := by norm_num [vLine]
  have h3 : vLine 3 t = vLine 2 t + 1 := by
    unfold vLine
    push_cast
    ring
  have hne : vLine 2 t ≠ 0 :=
    GlobalTheory.PerronKernel.ne_zero_of_re (σ := 2) (t := t) (by norm_num)
  have hne' : vLine 2 t + 1 ≠ 0 := by
    rw [← h3]
    exact GlobalTheory.PerronKernel.ne_zero_of_re (σ := 3) (t := t) (by norm_num)
  have hL : LSeries psiCoeff (vLine 2 t) =
      -(deriv riemannZeta (vLine 2 t) / riemannZeta (vLine 2 t)) := by
    rw [← neg_div]
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := vLine 2 t) (by norm_num [vLine])
  dsimp only [perronTerm]
  rw [h3, shifted_series, hL, ← h2]
  exact perron_fraction _ _ _ (by exact_mod_cast hx.ne') hne hne'

private theorem vertical_eq (x T : ℝ) (hx : 0 < x) :
    vertical x T = (1 / (2 * Real.pi) : ℂ) *
      ((x : ℂ) * (∫ t in (-T)..T, perronTerm psiCoeff x 2 t) -
        (∫ t in (-T)..T, perronTerm shiftedCoeff x 3 t)) := by
  have hs : LSeriesSummable psiCoeff ((3 / 2 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((3 / 2 : ℝ) : ℂ)) (by norm_num)
  have hf : Continuous (fun t : ℝ => (x : ℂ) * perronTerm psiCoeff x 2 t) :=
    continuous_const.mul (perronTerm_continuous (c := 2) hx (by norm_num) hs (by norm_num))
  have hg : Continuous (perronTerm shiftedCoeff x 3) :=
    perronTerm_continuous (c := 3) hx (by norm_num) (shifted_summable hs) (by norm_num)
  unfold vertical
  congr 1
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  exact (perron_difference x t hx).symm

/-- The two sums on the Perron lines combine at every finite truncation height. -/
theorem vertical_hasSum (x T : ℝ) (hx : 0 < x) :
    HasSum (fun a : ℕ => (ArithmeticFunction.vonMangoldt a : ℂ) *
      ((x : ℂ) * kernel (x / a) 2 T - (a : ℂ) * kernel (x / a) 3 T)) (vertical x T) := by
  have hs : LSeriesSummable psiCoeff ((2 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((2 : ℝ) : ℂ)) (by norm_num)
  have hs' : LSeriesSummable shiftedCoeff ((3 : ℝ) : ℂ) := by
    rw [show ((3 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) + 1 by norm_num]
    exact shifted_summable hs
  have ha := GlobalTheory.PerronPsi.interchange psiCoeff (by simp [psiCoeff])
    (c := 2) T (by norm_num) hx hs
  have hb := GlobalTheory.PerronPsi.interchange shiftedCoeff (by simp [shiftedCoeff])
    (c := 3) T (by norm_num) hx hs'
  have h := HasSum.mul_left (1 / (2 * Real.pi) : ℂ) ((ha.mul_left (x : ℂ)).sub hb)
  rw [vertical_eq x T hx]
  unfold perronTerm vLine
  refine h.congr_fun ?_
  intro n
  dsimp only [kernel, shiftedCoeff, psiCoeff]
  ring

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
