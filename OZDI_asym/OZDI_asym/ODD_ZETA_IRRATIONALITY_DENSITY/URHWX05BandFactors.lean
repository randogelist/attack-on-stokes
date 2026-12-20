import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Band
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Polynomials

/-!
# WX-05. Stability of the half-band estimate under rational correction

All bounds here concern high ordinates. Each individual linear
factor has norm at least one there, even on a boundary line.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

namespace BandGrowth

variable {f g : ℂ → ℂ}

theorem eventually_eq (hf : BandGrowth f)
    (he : ∀ᶠ T : ℝ in atTop, ∀ s : ℂ, |s.im| = T → f s = g s) : BandGrowth g := by
  obtain ⟨C, d, h⟩ := hf
  refine ⟨C, d, ?_⟩
  filter_upwards [h, he] with T ht hu s hs ha hb
  rw [← hu s hs]
  exact ht s hs ha hb

theorem mul (hf : BandGrowth f) (hg : BandGrowth g) :
    BandGrowth (fun s => f s * g s) := by
  obtain ⟨C, d, hu⟩ := hf
  obtain ⟨A, n, hv⟩ := hg
  refine ⟨|C| + |A|, max d n, ?_⟩
  filter_upwards [hu, hv, eventually_ge_atTop (1 : ℝ)] with T ht hw hp s hs ha hb
  have hn : 0 ≤ T := by linarith
  rw [norm_mul, add_mul, Real.exp_add]
  have h (c : ℝ) (j : ℕ) (hj : j ≤ max d n) :
      Real.exp (c * T ^ j) ≤ Real.exp (|c| * T ^ max d n) :=
    Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hp hj)
      (pow_nonneg hn _) (abs_nonneg _))
  exact mul_le_mul ((ht s hs ha hb).trans (h C d (le_max_left _ _)))
    ((hw s hs ha hb).trans (h A n (le_max_right _ _))) (norm_nonneg _) (Real.exp_pos _).le

theorem constant (a : ℂ) : BandGrowth (fun _ => a) := by
  refine ⟨‖a‖, 0, Eventually.of_forall fun T _ _ _ _ => ?_⟩
  rw [pow_zero, mul_one]
  linarith [Real.add_one_le_exp ‖a‖]

theorem linear (a : ℂ) : BandGrowth (fun z => z - a) := by
  refine ⟨3 + ‖a‖, 1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T ht s hs ha hb
  have hn := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_nonneg (show 0 ≤ s.re by linarith), hs] at hn
  rw [pow_one]
  nlinarith [norm_sub_le s a, norm_nonneg a, Real.add_one_le_exp ((3 + ‖a‖) * T)]

theorem inverse_linear (a : ℂ) : BandGrowth (fun z => (z - a)⁻¹) := by
  refine ⟨0, 0, ?_⟩
  filter_upwards [eventually_ge_atTop (|a.im| + 1)] with T ht s hs _ _
  have hn := Complex.abs_im_le_norm (s - a)
  rw [Complex.sub_im] at hn
  have hh : |s.im| ≤ |s.im - a.im| + |a.im| := by
    simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add s.im a.im
  rw [zero_mul, Real.exp_zero, norm_inv]
  exact inv_le_one_of_one_le₀ (by linarith)

theorem roots (S : Multiset ℂ) :
    BandGrowth (fun s : ℂ => (S.map (s - ·)).prod) ∧
    BandGrowth (fun s : ℂ => ((S.map (s - ·)).prod)⁻¹) := by
  induction S using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, inv_one]; exact ⟨constant 1, constant 1⟩
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]
    exact ⟨(linear a).mul ih.1, (inverse_linear a).mul ih.2⟩

theorem rational (P D : Polynomial ℂ) : BandGrowth (fun s => P.eval s / D.eval s) := by
  simp only [div_eq_mul_inv, (IsAlgClosed.splits P).eval_eq_prod_roots,
    (IsAlgClosed.splits D).eval_eq_prod_roots, mul_inv]
  exact ((constant P.leadingCoeff).mul (roots P.roots).1).mul
    ((constant D.leadingCoeff⁻¹).mul (roots D.roots).2)

end BandGrowth

end Secondgen.Admission.OddURH.WX05

end
