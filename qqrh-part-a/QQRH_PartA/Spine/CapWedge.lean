import RHRed.LocalCap
import RHMaster.QQRHClosure

/-!
Project route to all slopes before applying the cofinal criterion.
The source is RHRed.Box.cap, which already excludes right-hand zeros
when used at a suitable scale. This file does not use Part B or CX_this.
-/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA
open RHRed.Box

private theorem re_le_half_of_xi_zero {z : ℂ} (hxi : AWPIRH.xi z = 0) :
    z.re ≤ 1 / 2 := by
  apply le_of_not_gt
  intro hhalf
  have hstrip := AngularMaster.xi_zero_mem_critical_strip hxi
  have hzeta := (AngularMaster.nontrivialZero_of_xi_zero hxi).1
  have hz : z ∈ zeros (|z.im| + 1) := by
    refine ⟨hstrip.1, hstrip.2, by linarith, ?_⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzeta
  let δ : ℝ := z.re - 1 / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  let y : ℝ := 4 + 2 / δ
  have hy : 4 ≤ y := le_add_of_nonneg_right (by positivity)
  have he : 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hc := cap he hz
  rw [Real.sqrt_eq_rpow] at hc
  have hp := Real.exp_pos y
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hp _) hc
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow hp, Real.log_rpow hp, Real.log_exp] at hl
  have hprod : δ * y = 4 * δ + 2 := by
    dsimp [y]
    field_simp
    <;> ring
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  dsimp only [δ] at hprod hd
  linarith only [hprod, hd, hl, hlog]

/-- Reflection supplies the other half of the bound for a strip zero. -/
theorem allSlopes_of_project_cap : RHMaster.AllSlopeQQRH := by
  intro m _hm s hs0 hs1 hwedge hzeta
  have hxi : AWPIRH.xi s = 0 := by
    apply AWPIRH.xi_zero_of_nontrivialZero
    refine ⟨hzeta, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp [Complex.mul_re] at hre
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro he
      rw [he, Complex.one_re] at hs1
      exact (lt_irrefl _ hs1)
  have href : AWPIRH.xi (1 - s) = 0 := (AWPIRH.xi_reflection s).trans hxi
  have hu := re_le_half_of_xi_zero hxi
  have hl := re_le_half_of_xi_zero href
  rw [Complex.sub_re, Complex.one_re] at hl
  have hline : s.re = 1 / 2 := by linarith only [hu, hl]
  rw [hline, sub_self, abs_zero, mul_zero] at hwedge
  exact (not_lt_of_ge (abs_nonneg s.im)) hwedge

theorem cofinal_of_project_cap : RHMaster.CofinalSlopeQQRH :=
  RHMaster.cofinalSlopeQQRH_of_all allSlopes_of_project_cap

end QQRHPrimeRootArithmetic.PartA
