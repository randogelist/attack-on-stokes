import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBracketBound

/-!
# Propagating the power errors to the Taylor coefficients

The bracket and its derivatives are unchanged. The binomial sum in
the product rule contributes at most 2^12, and the factorial in the
Taylor coefficient absorbs the growth of the power errors.
-/

noncomputable section
namespace BKQ

def emLinCoeff (a : ℂ) (F : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ((∑ k ∈ Finset.Ico 1 16, F k n) +
    ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) * F 16 i * emBracketD a (n-i))

private theorem emLinCoeff_sub (a : ℂ) (F G : ℕ → ℕ → ℂ) (n : ℕ) :
    emLinCoeff a F n - emLinCoeff a G n =
      emLinCoeff a (fun k i => F k i - G k i) n := by
  simp only [emLinCoeff, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem emLinCoeff_growth (n : ℕ) (hn : n < 13) :
    (4 : ℝ)^n ≤ 11 * (n.factorial : ℝ) := by
  interval_cases n <;> norm_num [Nat.factorial]

private theorem emLinCoeff_choose (n : ℕ) (hn : n < 13) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) ≤ 4096 := by
  rw [← Nat.cast_sum, Nat.sum_range_choose]
  have h : (2 : ℕ)^n ≤ 4096 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega : n ≤ 12)).trans (by norm_num)
  exact_mod_cast h

theorem emLinCoeff_error (a : ℂ) (ha : ‖a‖ ≤ 15) (hd : 12 ≤ ‖a-1‖)
    (F G : ℕ → ℕ → ℂ) (n : ℕ) (hn : n < 13)
    (he : ∀ k : ℕ, 1 ≤ k → k ≤ 16 → ∀ i : ℕ, i ≤ n →
      ‖F k i - G k i‖ ≤ 4^i * (2 / 10^14 : ℝ)) :
    ‖emLinCoeff a F n - emLinCoeff a G n‖ ≤ 1 / 10^8 := by
  let E := (4 : ℝ)^n * (2 / 10^14 : ℝ)
  have hE : 0 ≤ E := by unfold E; positivity
  have hu (k : ℕ) (hl : 1 ≤ k) (hk : k ≤ 16) (i : ℕ) (hi : i ≤ n) :
      ‖F k i - G k i‖ ≤ E :=
    (he k hl hk i hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hi) (by norm_num))
  have hs : ‖∑ k ∈ Finset.Ico 1 16, (F k n - G k n)‖ ≤ 15 * E := by
    calc
      _ ≤ ∑ _k ∈ Finset.Ico (1 : ℕ) 16, E := by
        refine norm_sum_le_of_le _ fun k hk => ?_
        obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hk
        exact hu k hl hh.le n le_rfl
      _ = 15 * E := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; norm_num
  have ht : ‖∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) * (F 16 i - G 16 i) *
      emBracketD a (n-i)‖ ≤ 4096 * E * 4 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * E * 4 := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hu 16 (by norm_num) le_rfl i hi')
          (Nat.cast_nonneg _)) (emBracketD_bound a ha hd (n-i) (by omega))
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hE)
      _ ≤ 4096 * E * 4 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (emLinCoeff_choose n hn) hE) (by norm_num)
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [emLinCoeff_sub, emLinCoeff, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ hp]
  refine (norm_add_le _ _).trans ((add_le_add hs ht).trans ?_)
  unfold E
  linarith only [emLinCoeff_growth n hn, hp]

end BKQ
end
