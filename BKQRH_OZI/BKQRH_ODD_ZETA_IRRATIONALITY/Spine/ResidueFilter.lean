import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePairs

/-!
# Additive characters for the residue class 1

The expression p − 1 in the divisibility test is a natural number.
The lower bound on p lets us use the same difference in the real phase.
-/

noncomputable section
open scoped BigOperators

namespace BKQ

/-- Orthogonality on the M residue classes. The sum is unnormalized. -/
theorem residue_filter (M p : ℕ) (hm : 0 < M) (hp : 1 ≤ p) :
    (∑ a ∈ Finset.range M, phaseChar 1 (((a : ℝ) / (M : ℝ)) * ((p : ℝ) - 1))) =
      if M ∣ p - 1 then (M : ℂ) else 0 := by
  let w := Complex.exp (2 * Real.pi * Complex.I * ((p - 1 : ℕ) : ℂ) / (M : ℂ))
  have hw : w = 1 ↔ M ∣ p - 1 :=
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := p - 1) hm.ne'
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow : w ^ M = 1 := by
    unfold w
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hM, mul_comm,
      Complex.exp_nat_mul_two_pi_mul_I]
  have hterm (a : ℕ) :
      phaseChar 1 (((a : ℝ) / (M : ℝ)) * ((p : ℝ) - 1)) = w ^ a := by
    unfold phaseChar w
    rw [← Complex.exp_nat_mul, Nat.cast_sub hp]
    congr 1
    push_cast
    ring
  calc
    _ = ∑ a ∈ Finset.range M, w ^ a := Finset.sum_congr rfl fun a _ => hterm a
    _ = _ := by
      by_cases h : M ∣ p - 1
      · rw [if_pos h, hw.mpr h]
        simp
      · rw [if_neg h, geom_sum_eq (mt hw.mp h), hpow, sub_self, zero_div]

end BKQ
end
