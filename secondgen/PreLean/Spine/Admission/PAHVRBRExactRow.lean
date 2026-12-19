import PreLean.Spine.Admission.PAHVRBRCentered
import PreLean.Spine.Admission.PAHVRBRDiagonalRow

/-!
# Exact binomial response of a moving centered variable

The derivative of the centered polynomial rescales the value row by
8 · 4^k. Removing the term at 2 leaves the same geometric majorant
for the full series as for the finite arithmetic cutoff.
-/

namespace Secondgen.Admission

open Filter MvPolynomial BRRow
open scoped Topology

theorem PFunctional_centered (k : ℕ) (h : Index → ℂ) :
    PFunctional (brCentered k).vars (brCentered k) h =
      8 * ((4 : ℂ) ^ k * PFunctional (X (k, 0) : Poly).vars (X (k, 0)) h) := by
  let I := (brCentered k).vars ∪ (X (k, 0) : Poly).vars
  have h₁ : (brCentered k).vars ⊆ I := Finset.subset_union_left
  have h₂ : (X (k, 0) : Poly).vars ⊆ I := Finset.subset_union_right
  rw [← PFunctional_eq_vars I _ h₁, ← PFunctional_eq_vars I _ h₂]
  have hd (i : Index) : pderiv i (brCentered k) =
      C (8 * 4 ^ k) * pderiv i (X (k, 0) : Poly) := by
    rw [brCentered, brExtension, map_add, pderiv_C_mul, pderiv_C, add_zero]
  simp only [PFunctional, gradient, hd, evalP, map_mul, map_pow, map_ofNat,
    Finset.mul_sum, mul_assoc]

theorem ahvrBinomial_centered (k N : ℕ) :
    ahvrBinomial (brCentered k).vars (brCentered k) N =
      8 * ((4 : ℂ) ^ k * ahvrBinomial {(k, 0)} (X (k, 0)) N) := by
  simp only [ahvrBinomial, ahvrResponseSeq_eq, PFunctional_centered, vars_X, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  ring

private theorem exact_row_bound {k N : ℕ} (hk : N ≤ k) :
    ‖(4 : ℂ) ^ k * ahvrBinomial {(k, 0)} (X (k, 0)) N -
      (Real.log 2 : ℂ) / 8 * (5 / 4 : ℂ) ^ N‖ ≤
      (∑' n, ‖rowAtom n‖) * (8 / 9 : ℝ) ^ N := by
  have hs : HasSum (scaledTerm k N)
      ((4 : ℂ) ^ k * ahvrBinomial {(k, 0)} (X (k, 0)) N) := by
    refine ((ahvrBinomial_hasSum {(k, 0)} (X (k, 0)) N).mul_left ((4 : ℂ) ^ k)).congr_fun ?_
    intro n
    rw [value_atom, scaledTerm, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow]
    ring
  rw [← scaledTerm_one k N]
  refine (hs.sub (hasSum_ite_eq (1 : ℕ) (scaledTerm k N 1))).norm_le_of_bounded
    (rowAtom_summable.hasSum.mul_right ((8 / 9 : ℝ) ^ N)) ?_
  intro n
  by_cases hn : n = 1
  · subst n
    simp only [if_true, sub_self, norm_zero]
    positivity
  · rw [if_neg hn, sub_zero]
    exact scaledTerm_bound hk hn

theorem brExactRow_limit (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => ahvrBinomial (brCentered (k N)).vars (brCentered (k N)) N -
      (Real.log 2 : ℂ) * (5 / 4 : ℂ) ^ N) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (8 / 9 : ℝ)) (by norm_num)).const_mul (∑' n, ‖rowAtom n‖)
  rw [mul_zero] at ht
  have h : Tendsto (fun N => (4 : ℂ) ^ (k N) * ahvrBinomial {(k N, 0)} (X (k N, 0)) N -
      (Real.log 2 : ℂ) / 8 * (5 / 4 : ℂ) ^ N) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hk.mono fun _ hN => exact_row_bound hN) ht
  have h8 := h.const_mul (8 : ℂ)
  rw [mul_zero] at h8
  refine h8.congr' ?_
  filter_upwards with N
  rw [ahvrBinomial_centered]
  ring

end Secondgen.Admission
