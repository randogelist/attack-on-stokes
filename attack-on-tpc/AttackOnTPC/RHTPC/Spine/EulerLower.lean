import AttackOnTPC.RHTPC.Spine.AbelGap

/-!
# An elementary lower bound for the odd-prime Euler factor at zero

At cutoff six the shifts p-1 are 2 and 4. Inserting all subsequent
integer shifts, including the ones that do not come from primes, gives
a smaller product. Its exact finite value is (75/64) K/(K-1).
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def twinFactor (K : ℕ) : ℝ :=
  2 * ∏ p ∈ (Finset.Icc 3 K).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)^2)

private theorem twinFactor_succ (K : ℕ) (hK : 6 ≤ K) :
    twinFactor (K+1) =
      (if (K+1).Prime then 1 - 1 / (K : ℝ)^2 else 1) * twinFactor K := by
  have he : Finset.Icc 3 (K+1) = insert (K+1) (Finset.Icc 3 K) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold twinFactor
  rw [Finset.prod_filter, Finset.prod_filter, he, Finset.prod_insert (by simp),
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  ac_rfl

/-- Each shift J ≥ 6 contributes at least the factor 1-1/J².
Multiplication by this factor takes J/(J-1) to (J+1)/J. -/
theorem twinFactor_lower_finite (K : ℕ) (hK : 6 ≤ K) :
    (75/64 : ℝ) * (K : ℝ) / ((K : ℝ)-1) ≤ twinFactor K := by
  induction K, hK using Nat.le_induction with
  | base =>
    have hs : (Finset.Icc 3 6).filter Nat.Prime = ({3,5} : Finset ℕ) := by decide
    rw [twinFactor, hs, Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  | succ K hK ih =>
    have hk : (6 : ℝ) ≤ K := by exact_mod_cast hK
    have hk0 : 0 < (K : ℝ) := by linarith
    have hdiff : 0 < (K : ℝ)-1 := by linarith
    have hsq : 1 ≤ (K : ℝ)^2 := one_le_pow₀ (by linarith)
    have hnon : 0 ≤ 1 - 1 / (K : ℝ)^2 := sub_nonneg.mpr (div_le_self zero_le_one hsq)
    have hfac : 1 - 1 / (K : ℝ)^2 ≤
        (if (K+1).Prime then 1 - 1 / (K : ℝ)^2 else 1) := by
      split
      · exact le_rfl
      · exact sub_le_self _ (by positivity)
    rw [twinFactor_succ K hK, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    refine le_trans ?_ (mul_le_mul hfac ih (by positivity) (hnon.trans hfac))
    apply le_of_eq
    field_simp <;> ring

theorem twinFactor_lower (K : ℕ) (hK : 6 ≤ K) : (75/64 : ℝ) ≤ twinFactor K := by
  have hk : (6 : ℝ) ≤ K := by exact_mod_cast hK
  refine le_trans ?_ (twinFactor_lower_finite K hK)
  apply (le_div_iff₀ (by linarith : 0 < (K : ℝ)-1)).mpr
  linarith

end AttackOnTPC.RHTPC

