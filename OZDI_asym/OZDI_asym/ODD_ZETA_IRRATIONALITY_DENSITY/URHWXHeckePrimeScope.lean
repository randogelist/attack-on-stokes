import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePrimeTail
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Sharpness of the absolute convergence bound in WX-01

The unit coefficients at the exact d-th powers of primes attain the
abscissa 1/d. This example concerns the discrepancy series alone.
It makes no assertion about continuations of selected L-functions.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01.PrimeScope

open Filter
open scoped Classical

def spike (d n : ℕ) : ℂ := if ∃ p : ℕ, p.Prime ∧ p ^ d = n then 1 else 0

theorem passes {d : ℕ} (hd : 0 < d) : PrimeMatch (spike d) 0 d := by
  constructor
  · intro n hn
    by_cases h : ∃ p : ℕ, p.Prime ∧ p ^ d = n
    · obtain ⟨p, hp, he⟩ := h
      exact (isPrimePow_nat_iff n).mpr ⟨p, d, hp, hd, he⟩
    · exact (hn (by simp [spike, h])).elim
  · refine Eventually.of_forall fun p hp m _ hm => ?_
    change spike d (p ^ m) = 0
    unfold spike
    apply if_neg
    rintro ⟨q, hq, he⟩
    have hdiv : q ∣ p ^ m := he ▸ dvd_pow_self q hd.ne'
    have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdiv)
    subst q
    exact (Nat.pow_lt_pow_right hp.one_lt hm).ne he.symm
  · refine ⟨1, zero_le_one, fun p _ m _ => ?_⟩
    simp only [Pi.zero_apply, sub_zero, spike]
    split <;> simp

theorem boundary {d : ℕ} (hd : 0 < d) :
    ¬ LSeriesSummable (spike d - 0) ((1 / (d : ℝ) : ℝ) : ℂ) := by
  intro h
  let f := fun p : Nat.Primes => (p : ℕ) ^ d
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (Nat.pow_left_injective hd.ne' he)
  apply Nat.Primes.not_summable_one_div
  unfold LSeriesSummable at h
  refine (h.norm.comp_injective hi).congr fun p => ?_
  have hn : f p ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  have he : spike d (f p) = 1 := by
    unfold spike
    exact if_pos ⟨p.val, p.prop, rfl⟩
  rw [Function.comp_apply, LSeries.norm_term_eq, if_neg hn, Pi.sub_apply, Pi.zero_apply,
    sub_zero, he, norm_one, Complex.ofReal_re]
  dsimp only [f]
  rw [Nat.cast_pow, one_div (d : ℝ), Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hd.ne']

theorem sharp {d : ℕ} (hd : 0 < d) :
    LSeries.abscissaOfAbsConv (spike d - 0) = ((1 / (d : ℝ) : ℝ) : EReal) := by
  refine le_antisymm ((passes hd).abscissa hd) (le_of_not_gt fun h => ?_)
  exact boundary hd (LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using h))

#print axioms passes
#print axioms boundary
#print axioms sharp

end Secondgen.Admission.OddURH.WX01.PrimeScope

end
