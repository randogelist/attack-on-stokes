import RHRedPrimeRootDisc.Spine.Peak
import RHRedPrimeRootDisc.Spine.Exclusion

/-! Pass from the mass in a single interval to a logarithmic window.
The ordinary prime argument works at the original modulus. For roots we
first ensure that the modulus is divisible by 210. -/

namespace RHRedPrimeRootDisc
open PrimeSeedAdmissibility Filter

private theorem window_from_mass (P : ℕ → Prop) (M B : ℕ) [NeZero M] (hM : 4 ∣ M)
    (pick : ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 1 < q → M ∣ q → (q : ℝ) ≤ Real.log y ^ B →
      ∀ x : ℝ, 2 ≤ x → x ≤ y →
      2 / 5 * y < (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, coeff q n) →
      ∃ p : ℕ, P p ∧ p ≡ 1 [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ B →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, P p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W := by
  have hm : 1 < M := lt_of_lt_of_le (by decide : 1 < 4)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hM)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp pick
  filter_upwards [disc_mass M B hM, eventually_ge_atTop (0 : ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Y)]
    with W hmass hW h2 hYw k hk hq U hU
  obtain ⟨y, hlo, hhi, hsum⟩ := hmass k hk hq U hU
  have hw : Real.exp W ≤ Real.exp U := Real.exp_le_exp.mpr hU
  have hl : U < Real.log y := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos U) hlo
  have hqy := hq.trans (pow_le_pow_left₀ hW (hU.trans hl.le) B)
  have hq1 : 1 < M ^ k := one_lt_pow₀ hm (by omega)
  have hd : M ∣ M ^ k := by
    simpa only [pow_one] using pow_dvd_pow M (show 1 ≤ k by omega)
  obtain ⟨p, hp, hpq, hxp, hpy⟩ :=
    hY y ((hYw.trans hw).trans hlo.le) (M ^ k) hq1 hd hqy (Real.exp U) (h2.trans hw) hlo.le hsum
  refine ⟨p, hp, hpq, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos U) hxp
  · simpa only [Real.log_exp] using
      Real.log_le_log ((Real.exp_pos U).trans hxp) (hpy.trans hhi)

private theorem root_window_of_dvd (M A : ℕ) [NeZero M] (hM : 4 ∣ M) (h210 : 210 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W := by
  apply window_from_mass IsPrimeRoot M A hM
  filter_upwards [root_of_mass A] with y pick q hq hd
  exact pick q hq (dvd_trans h210 hd)

/-- The same cutoff works for every admissible exponent and every U ≥ W. -/
theorem uniform_prime_root_window (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W := by
  by_cases h : 210 ∣ M
  · exact root_window_of_dvd M A hM h
  have h4 : 4 ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hM
  have h210 : 210 ≤ M ^ 4 :=
    (show 210 ≤ (4 : ℕ) ^ 4 by decide).trans (pow_le_pow_left₀ (Nat.zero_le _) h4 4)
  have hbase : 210 * M ≤ M ^ 5 := by
    calc
      _ ≤ M ^ 4 * M := Nat.mul_le_mul_right M h210
      _ = M ^ 5 := (pow_succ M 4).symm
  have hd : M ∣ 210 * M := Nat.dvd_mul_left M 210
  letI : NeZero (210 * M) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne M)⟩
  filter_upwards [root_window_of_dvd (210 * M) (5 * A) (dvd_trans hM hd)
    (Nat.dvd_mul_right 210 M)] with W hw k hk hq U hU
  have hnat : (210 * M) ^ k ≤ (M ^ k) ^ 5 := by
    calc
      _ ≤ (M ^ 5) ^ k := pow_le_pow_left₀ (Nat.zero_le _) hbase k
      _ = (M ^ k) ^ 5 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 5 k]
  have hlarge : (((210 * M) ^ k : ℕ) : ℝ) ≤ W ^ (5 * A) := by
    calc
      _ ≤ ((M ^ k : ℕ) : ℝ) ^ 5 := by
        rw [← Nat.cast_pow]
        exact Nat.cast_le.mpr hnat
      _ ≤ (W ^ A) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq 5
      _ = W ^ (5 * A) := by rw [← pow_mul, Nat.mul_comm A 5]
  obtain ⟨p, hp, hpq, hl, hh⟩ := hw k hk hlarge U hU
  exact ⟨p, hp, hpq.of_dvd (pow_dvd_pow_of_dvd hd k), hl, hh⟩

/-- Recover the RH-RED signature from the prime-root window. -/
theorem prime_window (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k > 1, M ^ k ≤ W ^ A → ∀ U ∈ Set.Icc W (W ^ A),
      ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  filter_upwards [uniform_prime_root_window M A hM] with W hw k hk hq U hu
  obtain ⟨p, hr, hpq, hl, hh⟩ := hw k hk (by simpa only [Nat.cast_pow] using hq) U hu.1
  exact ⟨p, hr.1, hpq, hl.le, hh⟩

/-- Direct control using the original modulus and ordinary prime extraction. -/
theorem ordinary_window (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k > 1, M ^ k ≤ W ^ A → ∀ U ∈ Set.Icc W (W ^ A),
      ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  have hprime : ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W := by
    apply window_from_mass Nat.Prime M A hM
    filter_upwards [prime_of_mass A] with y pick q hq _
    exact pick q hq
  filter_upwards [hprime] with W hw k hk hq U hu
  obtain ⟨p, hp, hpq, hl, hh⟩ := hw k hk (by simpa only [Nat.cast_pow] using hq) U hu.1
  exact ⟨p, hp, hpq, hl.le, hh⟩

end RHRedPrimeRootDisc
