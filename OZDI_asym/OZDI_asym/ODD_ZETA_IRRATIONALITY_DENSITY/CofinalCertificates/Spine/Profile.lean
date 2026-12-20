import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.FloorMellin
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Identification of the disk profile on the real radius by the absolutely
convergent Dirichlet series and the reciprocal fractional part. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open OverflowResidueRH MeasureTheory

private theorem cast_dirichlet {s : ℝ} (hs : 1 < s) :
    ((∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ s : ℝ) : ℂ) = riemannZeta (s : ℂ) := by
  have hs' : 1 < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow hs']
  refine tsum_congr fun n => ?_
  have hn : 0 ≤ (n : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  simp only [Real.div_rpow zero_le_one hn s, Real.one_rpow, Complex.ofReal_div,
    Complex.ofReal_cpow hn, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]

private theorem diskProfile_euler {s : ℂ} (hs : 1 < s.re) :
    diskProfile ((s - 1) / s) = (s - 1) / s * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
  rw [diskProfile_eq (show 1 / 2 < s.re by linarith only [hs]), profile,
    entireRiemannXi_eq_completedRiemannZeta hs0 hs1,
    completedRiemannZeta_eq_GammaReal_mul_riemannZeta hs0 hg]
  field_simp [hs0, hg] <;> ring

theorem profile_real {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    diskProfile (r : ℂ) = 1 - (r : ℂ) *
      ↑((1 / (1 - r)) * (∫ t in (0 : ℝ)..1, fractInv t * t ^ ((1 / (1 - r)) - 1))) := by
  let s : ℝ := 1 / (1 - r)
  have hd : 0 < 1 - r := sub_pos.mpr hr'
  have hs : 1 < s := (lt_div_iff₀ hd).mpr (by linarith only [hr])
  have hs' : 1 < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
  have hs1 : (s : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    rw [he, Complex.one_re] at hs'
    exact lt_irrefl _ hs'
  have he : (r : ℂ) = ((s : ℂ) - 1) / (s : ℂ) := by
    have h : r = (s - 1) / s := by
      rw [eq_div_iff (zero_lt_one.trans hs).ne']
      dsimp only [s]
      field_simp [hd.ne'] <;> ring
    simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one] using
      congrArg Complex.ofReal h
  change diskProfile (r : ℂ) = 1 - (r : ℂ) *
    ↑(s * (∫ t in (0 : ℝ)..1, fractInv t * t ^ (s - 1)))
  rw [fract_mellin hs]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
    cast_dirichlet hs]
  rw [he, diskProfile_euler hs']
  field_simp [hs0, hs1] <;> ring

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
