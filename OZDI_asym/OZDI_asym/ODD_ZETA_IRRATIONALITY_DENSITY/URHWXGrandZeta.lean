import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandOrder
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Labels
import RiemannHypothesis.Xi.RiemannHypothesisBridge

/-!
# A concrete product for the principal zeta object

Use the character of modulus one for the arithmetic logarithm. The
entire function is xi, including its values at 0 and 1. Its zero
predicate is the one in Mathlib's statement of the Riemann hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Xi

open ArithmeticFunction OverflowResidueRH

def label : WX03.Label := ⟨1, inferInstance, 1⟩

theorem finitePart_eq : label.value = riemannZeta := by
  change (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta
  exact DirichletCharacter.LFunction_modOne_eq

theorem coeff_support (n : ℕ) (hn : label.coeff n ≠ 0) : IsPrimePow n := by
  by_contra h
  exact hn (by simp [WX03.Label.coeff, vonMangoldt_eq_zero_iff.mpr h])

theorem coeff_power {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    label.coeff (p^k) = 1 / (k : ℂ) := by
  have hl : (Real.log p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hu : label.χ (p^k : ℕ) = 1 := by
    change (1 : DirichletCharacter ℂ 1) ((↑(p^k) : ZMod 1)) = 1
    rw [Subsingleton.elim ((↑(p^k) : ZMod 1)) 1, map_one]
  rw [WX03.Label.coeff, hu, one_mul, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp,
    Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  simpa only [one_mul] using mul_div_mul_right (1 : ℂ) (k : ℂ) hl

def factor (s : ℂ) : ℂ := (1/2 : ℂ) * s * (s-1) * Complex.Gammaℝ s

private theorem regular {s : ℂ} (hs : 1 < s.re) :
    s ≠ 0 ∧ s ≠ 1 ∧ Complex.Gammaℝ s ≠ 0 := by
  refine ⟨?_, ?_, Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)⟩
  · rintro rfl
    norm_num at hs
  · rintro rfl
    norm_num at hs

def object : Completed IsMathlibNontrivialZetaZero where
  value := entireRiemannXi
  entire := entireRiemannXi_differentiable
  factor := factor
  unit := by
    intro s hs
    obtain ⟨h0, h1, hg⟩ := regular hs
    have hhalf : (1/2 : ℂ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hhalf h0) (sub_ne_zero.mpr h1)) hg
  finitePart := riemannZeta
  coeff := label.coeff
  support := coeff_support
  expansion := by
    rw [← finitePart_eq]
    exact label.eulerLog
  product := by
    intro s hs
    obtain ⟨h0, h1, hg⟩ := regular hs
    rw [entireRiemannXi_eq_completedRiemannZeta h0 h1,
      completedRiemannZeta_eq_GammaReal_mul_riemannZeta h0 hg, factor]
    ring
  equation := by
    refine ⟨1, norm_one, fun s => ?_⟩
    rw [entireRiemannXi_one_sub, one_mul]
    exact EntireXi.schwarzReflection_holds s
  marks := fun _ => entireRiemannXi_eq_zero_iff_mathlib_nontrivial_zeta_zero.symm

theorem compact : object.completion.CompactLimits object.data.stat :=
  object.localEuler.compact_limits

end Xi

end Secondgen.Admission.OddURH.GrandReadout

end
