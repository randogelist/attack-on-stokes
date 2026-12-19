import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.OmittedAnchors
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.IteratedRows
import Mathlib.Data.Rat.BigOperators

/-!
# A rational approximation to the reciprocal odd-zeta moments

Taking two row iterations per binomial order makes the uniform error
decay geometrically even after the transform amplifies it by a factor of 2^k.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Anchored OZDIAsym.OddDensity

def approxSample (N j : ℕ) : ℂ := ((1 + iterateRow N j : ℝ) : ℂ)⁻¹

def diag (k : ℕ) : ℂ := delta (approxSample (2 * k)) k

theorem approxSample_rational (N j : ℕ) : ∃ q : ℚ, approxSample N j = (q : ℂ) := by
  obtain ⟨q, hq⟩ := iterateRow_rational N j
  refine ⟨(1 + q)⁻¹, ?_⟩
  rw [approxSample, hq, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ratCast,
    Rat.cast_inv, Rat.cast_add, Rat.cast_one]

theorem diag_rational (k : ℕ) : ∃ q : ℚ, diag k = (q : ℂ) := by
  let q (j : ℕ) := Classical.choose (approxSample_rational (2 * k) j)
  have hq (j : ℕ) : approxSample (2 * k) j = (q j : ℂ) :=
    Classical.choose_spec (approxSample_rational (2 * k) j)
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * (-1 : ℚ) ^ j * q j, ?_⟩
  simp only [diag, delta, hq, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one]

private theorem sites_nonneg {u : ℕ → ℝ} (hu : FiniteSiteSum u) (j : ℕ) :
    0 ≤ u j := by
  induction hu with
  | zero => exact le_rfl
  | site n _ => unfold dirichletSite; positivity
  | add _ _ ihu ihv => exact add_nonneg ihu ihv
  | half _ ihu => exact div_nonneg ihu (by norm_num)

private theorem inv_one_add_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(1 + x)⁻¹ - (1 + y)⁻¹| ≤ |x - y| := by
  have hp : 1 ≤ (1 + x) * (1 + y) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  rw [inv_sub_inv (by positivity : 1 + x ≠ 0) (by positivity : 1 + y ≠ 0), abs_div,
    abs_of_nonneg (zero_le_one.trans hp), add_sub_add_left_eq_sub, abs_sub_comm]
  exact div_le_self (abs_nonneg _) hp

theorem approxSample_error (N j : ℕ) :
    ‖(riemannZeta (3 + 2 * (j : ℂ)))⁻¹ - approxSample N j‖ ≤
      (139 / 216 : ℝ) ^ N * centered 0 := by
  have hc : 0 ≤ centered j := by
    rw [← (centered_sites j).tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  have hz : riemannZeta (3 + 2 * (j : ℂ)) = ((1 + centered j : ℝ) : ℂ) := by
    have he : ((2 * j + 3 : ℕ) : ℂ) = 3 + 2 * (j : ℂ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, add_comm]
    rw [Complex.ofReal_add, Complex.ofReal_one, centered_eq, he]
    ring
  rw [hz, approxSample, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (inv_one_add_bound hc (sites_nonneg (iterateRow_finiteSites N) j)).trans
    (iterateRow_error N j)

/-- The absolute sum of the binomial coefficients bounds the amplification. -/
theorem delta_lipschitz {f g : ℕ → ℂ} {B : ℝ} (k : ℕ)
    (h : ∀ j, ‖f j - g j‖ ≤ B) :
    ‖delta f k - delta g k‖ ≤ (2 : ℝ) ^ k * B := by
  have hsum : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  unfold delta
  rw [← Finset.sum_sub_distrib, ← hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one,
    one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _)

theorem diag_error (k : ℕ) :
    ‖delta (fun j => (riemannZeta (3 + 2 * (j : ℂ)))⁻¹) k - diag k‖ ≤
      (2 * (139 / 216 : ℝ) ^ 2) ^ k * centered 0 := by
  rw [diag, mul_pow, ← pow_mul, mul_assoc]
  exact delta_lipschitz k (approxSample_error (2 * k))

#print axioms diag_rational
#print axioms diag_error

end Secondgen.Admission.OddURH

end
