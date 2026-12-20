import CXFourthConverse.Analytic.Spine.Vertical
import CXFourthConverse.Sharp.Spine.Formula
import Mathlib.Analysis.Normed.Group.Tannery

/-!
Right-hand Perron integral for the first Riesz mean. The two kernels have
the same half value at an integer endpoint. Their weighted difference tends
to zero there, so all integer cutoffs retain the project's convention.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open Filter RHRed ArithmeticFunction
open scoped Topology

private def coeff (a : ℕ) : ℂ := (vonMangoldt a : ℂ)

private def perronAtom (x T : ℝ) (a : ℕ) : ℂ :=
  coeff a * ((x:ℂ)*kernel (x/a) 2 T - (a:ℂ)*kernel (x/a) 3 T)

private def hinge (x : ℝ) (a : ℕ) : ℂ :=
  coeff a * ((max (x-a) 0 : ℝ) : ℂ)

private theorem atom_limit (x : ℝ) (hx : 0 < x) (a : ℕ) :
    Tendsto (fun T => perronAtom x T a) atTop (𝓝 (hinge x a)) := by
  by_cases ha : a = 0
  · subst a
    simp [perronAtom, hinge, coeff]
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  simp only [perronAtom, hinge, ← Complex.ofReal_natCast]
  exact tendsto_const_nhds.mul (kernel_difference x a hx ha')

private theorem kernel_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (y : ℝ) (d : ℕ) (T : ℝ), 0 < y → 0 < d → 1 ≤ T →
      ‖kernel y (d:ℝ) T‖ ≤ C*y^d := by
  obtain ⟨C,hC,h⟩ := GlobalTheory.PerronPsi.kernel_bound
  refine ⟨C+1, by positivity, ?_⟩
  intro y d T hy hd hT
  let a : ℂ := if 1 ≤ y then 1 else 0
  have ha : ‖a‖ ≤ y^d := by
    unfold a
    split_ifs with h1
    · rw [norm_one]
      exact one_le_pow₀ h1
    · rw [norm_zero]
      positivity
  have hb : ‖kernel y (d:ℝ) T - a‖ ≤ C*y^(d:ℝ) :=
    (h y d T hy (Nat.cast_pos.mpr hd) hT).1
  rw [Real.rpow_natCast] at hb
  have ht := norm_add_le (kernel y (d:ℝ) T - a) a
  rw [sub_add_cancel] at ht
  linarith only [ht, ha, hb]

private theorem atom_domination (x : ℝ) (hx : 0 < x) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ᶠ T in atTop, ∀ a : ℕ, ‖perronAtom x T a‖ ≤ B a := by
  obtain ⟨C,hC,h⟩ := kernel_majorant
  have hs : Summable (LSeries.term coeff 2) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
  refine ⟨fun a => (2*C*x^3)*‖LSeries.term coeff 2 a‖,
    (summable_norm_iff.mpr hs).mul_left _, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  intro a
  by_cases ha : a = 0
  · subst a
    simp [perronAtom, coeff]
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hy : 0 < x/a := div_pos hx ha'
  have h₂ : ‖kernel (x/a) 2 T‖ ≤ C*(x/a)^2 := by
    simpa using h _ 2 T hy (by decide) hT
  have h₃ : ‖kernel (x/a) 3 T‖ ≤ C*(x/a)^3 := by
    simpa using h _ 3 T hy (by decide) hT
  rw [perronAtom, norm_mul, LSeries.norm_term_eq, if_neg ha,
    Complex.re_ofNat, Real.rpow_two]
  calc
    _ ≤ ‖coeff a‖ * (x*(C*(x/a)^2) + (a:ℝ)*(C*(x/a)^3)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hx.le, Complex.norm_natCast]
      exact add_le_add (mul_le_mul_of_nonneg_left h₂ hx.le)
        (mul_le_mul_of_nonneg_left h₃ ha'.le)
    _ = _ := by field_simp <;> ring

private theorem sum_hinge (n : ℕ) :
    (∑' a : ℕ, hinge n a) = (primeSum n : ℂ) := by
  have hs : HasSum (hinge n) (∑ a ∈ Finset.Icc 0 n, hinge n a) := by
    apply hasSum_sum_of_ne_finset_zero
    intro a ha
    have hna : n < a := by simp at ha; omega
    have hle : (n:ℝ) ≤ a := by exact_mod_cast hna.le
    simp [hinge, max_eq_right (sub_nonpos.mpr hle)]
  rw [hs.tsum_eq, primeSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : (a:ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2
  rw [hinge, max_eq_left (sub_nonneg.mpr hle), Complex.ofReal_mul, mul_comm] <;> rfl

/-- The arithmetic side of the contour argument, for the actual Λ. -/
theorem vertical_limit (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (vertical n) atTop (𝓝 (primeSum n : ℂ)) := by
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨B,hB,hdom⟩ := atom_domination n hx
  have hv : vertical n = fun T => ∑' a : ℕ, perronAtom n T a := by
    funext T
    exact (vertical_hasSum n T hx).tsum_eq.symm
  rw [hv, ← sum_hinge]
  exact tendsto_tsum_of_dominated_convergence (f := perronAtom n) (g := hinge n)
    hB (atom_limit n hx) hdom

#print axioms vertical_limit

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
