import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Shift
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Split
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# WX-06. Abel summation for the signed real prefix

The boundary term involves the signed prefix. Its growth at a real
point of absolute convergence gives decay throughout the open half-plane
to the right of that point.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter
open scoped Topology ComplexConjugate

variable {E : ℕ → ℂ} {x : ℝ} {t : ℂ}

private theorem prefix_boundary (hx : 0 < x) (h : LSeriesSummable E x)
    (ht : x < t.re) :
    Tendsto (LSeries.term (prefixPlus E - prefixMinus E) t) atTop (𝓝 0) := by
  obtain ⟨C, hc⟩ := prefix_growth hx h
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ)^(-(t.re - x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp hn).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  rw [LSeries.norm_term_eq, if_neg hn'.ne', prefix_split, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ C * (n : ℝ)^x / (n : ℝ)^t.re :=
      div_le_div_of_nonneg_right (hc n hn'.ne') (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [neg_sub, Real.rpow_sub hp, mul_div_assoc]

private theorem prefix_twice_summable (h : LSeriesSummable E x) (ht : x < t.re) :
    Summable (LSeries.term (twiceReal E) t) := by
  have he : Summable (LSeries.term E t) :=
    LSeriesSummable.of_re_le_re (s := (x : ℂ)) (s' := t) ht.le h
  apply Summable.of_norm
  refine (he.norm.mul_left 2).of_nonneg_of_le (fun n => norm_nonneg _) ?_
  intro n
  change ‖LSeries.term (twiceReal E) t n‖ ≤ 2 * ‖LSeries.term E t n‖
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.norm_term_eq, if_neg hn, LSeries.norm_term_eq, if_neg hn, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [twiceReal, two_mul]
  simpa only [Complex.norm_conj] using norm_add_le (E n) (conj (E n))

theorem prefix_sum (hx : 3/2 < x) (h : LSeriesSummable E x) (hl : LSeries.abscissaOfAbsConv (prefixMinus E) ≤ ((5/2 : ℝ) : EReal))
    (ht : x < t.re) :
    LSeries (twiceReal E) t =
      abelTransform (prefixPlus E) t - abelTransform (prefixMinus E) t := by
  have hx0 : 0 < x := by linarith only [hx]
  have ht0 := hx0.trans ht
  have hp := (abel_at (prefixPlus_zero E) (prefixPlus_abscissa hx0 h)
    ht0 (by linarith only [ht])).1
  have hm := (abel_at (prefixMinus_zero E) hl
    ht0 (by linarith only [hx, ht])).1
  have h0 : (prefixPlus E - prefixMinus E) 0 = 0 := by
    rw [Pi.sub_apply, prefixPlus_zero, prefixMinus_zero, sub_zero]
  have hab : HasSum (fun n => abelTerm (prefixPlus E - prefixMinus E) n t)
      (abelTransform (prefixPlus E) t - abelTransform (prefixMinus E) t) := by
    have he : (fun n => abelTerm (prefixPlus E - prefixMinus E) n t) =
        fun n => abelTerm (prefixPlus E) n t - abelTerm (prefixMinus E) n t := by
      funext n
      simp only [abelTerm, Pi.sub_apply, sub_mul]
    rw [he]
    exact hp.hasSum.sub hm.hasSum
  have hleft : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, abelTerm (prefixPlus E - prefixMinus E) n t) +
        LSeries.term (prefixPlus E - prefixMinus E) t N)
      atTop (𝓝 ((abelTransform (prefixPlus E) t - abelTransform (prefixMinus E) t) + 0)) :=
    hab.tendsto_sum_nat.add (prefix_boundary hx0 h ht)
  rw [add_zero] at hleft
  simp_rw [abelTransform_finite h0 (prefix_step E) t] at hleft
  have hright : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (N+1), LSeries.term (twiceReal E) t n)
      atTop (𝓝 (LSeries (twiceReal E) t)) :=
    (prefix_twice_summable h ht).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hright hleft

#print axioms prefix_boundary
#print axioms prefix_twice_summable
#print axioms prefix_sum

end Secondgen.Admission.OddURH.WX06

end
