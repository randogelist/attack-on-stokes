import OddZeta.Uniform10r3.Spine.Excess
import OddZeta.Uniform10r3.Spine.OrdinaryDet

/-!
For k nodes, the monic polynomial vanishing at all nodes reduces every
row with exponent at least k. One expansion costs at most 2^k. For
distinct exponents below k+b, the sum of the excesses is at most b².
Thus at fixed b the cost has logarithm O_b(k).
-/
noncomputable section
namespace UniformOddZeta.Alternant

private theorem coeff_bound {k : ℕ} (z : Fin k → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (S : Finset (Fin k)) : ‖∏ j ∈ S, -z j‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun j _ => (norm_neg _).le.trans (hz j))

private theorem sum_bound {k : ℕ} (f : Finset (Fin k) → ℂ) (B : ℝ)
    (hb : 0 ≤ B) (hf : ∀ S : Finset (Fin k), S ≠ ∅ → ‖f S‖ ≤ B) :
    ‖∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, f S‖ ≤ (2:ℝ)^k * B := by
  let U := (Finset.univ : Finset (Fin k)).powerset
  have hc : ((U.erase ∅).card : ℝ) ≤ (2:ℝ)^k := by
    have hu : U.card = 2^k := by simp [U]
    have ht : (U.erase ∅).card ≤ 2^k := (Finset.card_le_card (Finset.erase_subset _ _)).trans hu.le
    exact_mod_cast ht
  calc
    _ ≤ ∑ S ∈ U.erase ∅, ‖f S‖ := norm_sum_le _ _
    _ ≤ ∑ _S ∈ U.erase ∅, B :=
      Finset.sum_le_sum (fun S h => hf S (Finset.mem_erase.mp h).1)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hb

theorem alternant_excess {k : ℕ} (z : Fin k → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (d : ℕ) (e : Fin k → ℕ) (hd : excess e ≤ d) :
    ‖(powers e z).det‖ ≤ ((2:ℝ)^k)^d * ‖(Matrix.vandermonde z).det‖ := by
  induction d generalizing e with
  | zero =>
    have hl : ∀ i, e i < k := by
      intro i
      have ht : e i + 1 - k ≤ excess e :=
        Finset.single_le_sum (f := fun j => e j + 1 - k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [pow_zero, one_mul]
    exact norm_powers_det_le_vandermonde e z hl
  | succ d ih =>
    by_cases h : ∀ i, e i < k
    · refine (norm_powers_det_le_vandermonde e z h).trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
      exact one_le_pow₀ (one_le_pow₀ (by norm_num))
    obtain ⟨i, hn⟩ := not_forall.mp h
    have hi := le_of_not_gt hn
    rw [monomial_step e z i hi, norm_neg, pow_succ' ((2:ℝ)^k), mul_assoc ((2:ℝ)^k)]
    refine sum_bound _ _ (by positivity) ?_
    intro S hs
    have lt := excess_update_lt e i S.card hi (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_bound z hz S)).trans (ih _ (by omega))

theorem alternant_bound {k : ℕ} (e : Fin k → ℕ) (z : Fin k → ℂ) (b : ℕ)
    (hz : ∀ j, ‖z j‖ ≤ 1) (he : ∀ i, e i < k+b) :
    ‖(powers e z).det‖ ≤ ((2:ℝ)^k)^(b^2) * ‖(Matrix.vandermonde z).det‖ := by
  by_cases hi : Function.Injective e
  · exact alternant_excess z hz _ e (excess_le_sq e b hi he)
  · rw [norm_powers_det_zero e z hi]
    positivity

end UniformOddZeta.Alternant
