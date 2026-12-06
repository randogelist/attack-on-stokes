import OddZetaConditional.Zeta3Native.SharpWeights
import Mathlib.Analysis.SumIntegralComparisons
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega

/-!
# Literal cosine formula and principal correction bound

The principal sharp prime sum is identified with its finite weighted cosine
sum. The real part of its continuous principal correction is bounded by the
same finite weight mass. Both statements concern the actual definitions in
`LanglandsAssembly.AHVRPNTSharpCutoff`; no reconstruction or arithmetic estimate
is assumed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff
open Zeta3Native.SharpWeights

namespace Zeta3Native.SharpCosine

/-- Positive real bases have the literal weighted cosine as the real part of
their negative complex power. -/
theorem ofReal_cpow_neg_re (u σ t : ℝ) (hu : 0 < u) :
    ((u : ℂ) ^ (-(⟨σ, t⟩ : ℂ))).re =
      u ^ (-σ) * Real.cos (t * Real.log u) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le, Complex.exp_re, Real.rpow_def_of_pos hu]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, mul_neg, neg_mul, Real.cos_neg, mul_comm]

/-- The shared arithmetic coefficient is literally von Mangoldt at modulus one. -/
theorem principal_twistCoeff (n : ℕ) :
    twistCoeff (1 : DirichletCharacter ℂ 1) n =
      (ArithmeticFunction.vonMangoldt n : ℂ) := by
  unfold twistCoeff
  rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_mul]

/-- Exact real-part identification of the actual finite principal prime sum. -/
theorem principal_primeSum_re (X : ℕ) (σ t : ℝ) :
    (primeSum (1 : DirichletCharacter ℂ 1) X (⟨σ, t⟩ : ℂ)).re =
      ∑ n ∈ Finset.Icc 1 X,
        ArithmeticFunction.vonMangoldt n * weight σ n * Real.cos (t * Real.log (n : ℝ)) := by
  have hrange : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : twistCoeff (1 : DirichletCharacter ℂ 1) 0 = 0 := by
    rw [principal_twistCoeff]
    simp
  have hznot : (0 : ℕ) ∉ Finset.Icc 1 X := by simp
  rw [primeSum, hrange, Finset.sum_insert hznot, LSeries.term_zero,
    zero_add, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : 0 < (n : ℝ) := by
    have hn1 := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (show 0 < n by omega)
  rw [LSeries.term_def₀ hzero, principal_twistCoeff]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [← Complex.ofReal_natCast n, ofReal_cpow_neg_re (n : ℝ) σ t hnpos]
  simp only [weight, mul_assoc]

/-- For a nonnegative real abscissa, the principal correction is bounded by the
finite weight mass, uniformly in the height. -/
theorem principal_integral_re_le_weightMass (X : ℕ) (hX : 1 ≤ X)
    (σ t : ℝ) (hσ : 0 ≤ σ) :
    (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ))).re ≤
      weightMass σ X := by
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hanti : AntitoneOn (fun u : ℝ => u ^ (-σ)) (Icc (1 : ℝ) (X : ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha.1) hab
      (neg_nonpos.mpr hσ)
  calc
    (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ))).re ≤
        ‖∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ))‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ∫ u in (1 : ℝ)..(X : ℝ), ‖(u : ℂ) ^ (-(⟨σ, t⟩ : ℂ))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hXR
    _ = ∫ u in (1 : ℝ)..(X : ℝ), u ^ (-σ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hXR] at hu
      have hu0 : 0 < u := zero_lt_one.trans_le hu.1
      simpa only [Complex.neg_re] using
        Complex.norm_cpow_eq_rpow_re_of_pos hu0 (-(⟨σ, t⟩ : ℂ))
    _ ≤ ∑ n ∈ Finset.Ico 1 X, weight σ n := by
      simpa only [Nat.cast_one, weight] using
        (AntitoneOn.integral_le_sum_Ico (f := fun u : ℝ => u ^ (-σ)) hX
          (by simpa only [Nat.cast_one] using hanti))
    _ ≤ weightMass σ X := by
      unfold weightMass
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2.le⟩
      · intro n _ _
        exact Real.rpow_nonneg (Nat.cast_nonneg n) (-σ)

end Zeta3Native.SharpCosine
