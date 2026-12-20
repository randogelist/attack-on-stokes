import RHRedPrimeRoot.Spine.Peak
import RHRedPrimeRoot.Spine.Transfer
import RHRedPrimeRoot.Spine.Predecessor
import RHRedPrimeRoot.Spine.Counting

/-! A single large fixed-level sum suffices. The common multiplicative
width depends on M. The lower cutoff may also depend on A. -/

namespace RHRedPrimeRoot
open PrimeSeedAdmissibility RHRedWeakPNT Filter

private theorem root_of_gap {q : ℕ} (hq : 1 < q) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hq2 : (q : ℝ) ^ 2 ≤ y)
    (hold : (q.totient : ℝ) * thetaAP q 1 x ≤ y / 100)
    (hnew : 22 / 25 * y ≤ (q.totient : ℝ) * thetaAP q 1 y)
    (hbudget : (q.totient : ℝ) * ((Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y) ≤
      4 / 5 * y) :
    ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  by_contra hn
  have hc := mul_le_mul_of_nonneg_left (theta_no_root hq hx hxy hq2 hn)
    (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  rw [mul_add] at hc
  linarith only [hc, hold, hnew, hbudget, hx, hxy]

/-- Every sufficiently large multiplicative interval of this fixed ratio
contains a root in the prescribed unit progression, uniformly in k. -/
theorem multiplicative_root_window (M : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ A : ℕ, ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      ((M ^ k : ℕ) : ℝ) ≤ Real.log x ^ A →
      ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ D * x := by
  have hm := one_lt_base hM
  have hQ : 1 < M ^ 2 := one_lt_pow₀ hm (by decide)
  obtain ⟨L, hL, hpeak⟩ := fixed_peak (M ^ 2) hQ
  let C : ℝ := ((M ^ 2).totient : ℝ) * (Real.log 4 + 4) + 1
  have hC : 1 ≤ C := by
    have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    unfold C
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hD : 1 ≤ (L : ℝ) * (100 * C + 1) := by
    have hb : 1 ≤ 100 * C + 1 := by linarith
    exact hb.trans (le_mul_of_one_le_left (zero_le_one.trans hb) hL')
  refine ⟨(L : ℝ) * (100 * C + 1), hD, ?_⟩
  intro A
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (transfer_theta M A hM)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp (predecessor_budget A)
  filter_upwards [theta_upper M A hM, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop Y, eventually_ge_atTop Z] with x hupper hx hxY hxZ k hk hq
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let N := ⌊100 * C * x⌋₊ + 1
  have hNlo : 100 * C * x ≤ (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (100 * C * x)).le
  have hNhi : (N : ℝ) ≤ (100 * C + 1) * x := by
    have hc0 : 0 ≤ 100 * C * x := mul_nonneg (by linarith) hx0.le
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le hc0, hx1]
  obtain ⟨j, hj, hj', hmass⟩ := hpeak N (Nat.succ_pos _)
  have hlo : 100 * C * x ≤ (j : ℝ) := hNlo.trans (Nat.cast_le.mpr hj)
  have hxj : x ≤ (j : ℝ) :=
    (le_mul_of_one_le_left hx0.le (show 1 ≤ 100 * C by linarith)).trans hlo
  have hhi : (j : ℝ) ≤ (L : ℝ) * (100 * C + 1) * x := by
    calc
      _ ≤ ((L * N : ℕ) : ℝ) := Nat.cast_le.mpr hj'
      _ = (L : ℝ) * N := Nat.cast_mul _ _
      _ ≤ (L : ℝ) * ((100 * C + 1) * x) := mul_le_mul_of_nonneg_left hNhi (Nat.cast_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hqj : ((M ^ k : ℕ) : ℝ) ≤ Real.log (j : ℝ) ^ A :=
    hq.trans (pow_le_pow_left₀ (Real.log_nonneg hx1) (Real.log_le_log hx0 hxj) A)
  have hq1 : 1 < M ^ k := one_lt_pow₀ hm (by omega)
  have hdiv : M ∣ M ^ k := by
    simpa only [pow_one] using pow_dvd_pow M (show 1 ≤ k by omega)
  have heven : 2 ∣ M ^ k := dvd_trans (by decide : 2 ∣ 4) (dvd_trans hM hdiv)
  obtain ⟨hsq, hb⟩ := hZ _ (hxZ.trans hxj) _ hq1 heven hqj
  have hd := (abs_le.mp (hY _ (hxY.trans hxj) k hk hqj)).1
  have hnew : 22 / 25 * (j : ℝ) ≤ ((M ^ k).totient : ℝ) * thetaAP (M ^ k) 1 j := by
    linarith only [hmass, hd]
  have hu : ((M ^ k).totient : ℝ) * thetaAP (M ^ k) 1 x ≤ C * x := hupper k hk hq
  have hold : ((M ^ k).totient : ℝ) * thetaAP (M ^ k) 1 x ≤ (j : ℝ) / 100 := by
    linarith only [hu, hlo]
  obtain ⟨p, hr, hpq, hxp, hpj⟩ := root_of_gap hq1 hx hxj hsq hold hnew hb
  exact ⟨p, hr, hpq, hxp, hpj.trans hhi⟩

/-- One width for each fixed base, chosen before the growth exponent. -/
theorem fixed_log_root_window (M : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∃ H : ℝ, 0 < H ∧ ∀ A : ℕ, ∀ᶠ U : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      ((M ^ k : ℕ) : ℝ) ≤ U ^ A →
      ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + H := by
  obtain ⟨D, hD, h⟩ := multiplicative_root_window M hM
  have hd := Real.log_nonneg hD
  have hd0 := zero_lt_one.trans_le hD
  refine ⟨Real.log D + 1, by linarith, fun A => ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (h A)] with U hu k hk hq
  obtain ⟨p, hr, hpq, hlo, hhi⟩ := hu k hk (by simpa only [Real.log_exp] using hq)
  refine ⟨p, hr, hpq, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos U) hlo
  · have hb := Real.log_le_log ((Real.exp_pos U).trans hlo) hhi
    rw [Real.log_mul hd0.ne' (Real.exp_pos U).ne', Real.log_exp] at hb
    linarith only [hb]

/-- Every admissible growing logarithmic window contains an actual prime root.
The same cutoff covers all exponents k and all starting points U ≥ W. -/
theorem uniform_prime_root_window (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W := by
  obtain ⟨H, hH, h⟩ := fixed_log_root_window M hM
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (h A)
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop U₀]
    with W hW hw k hk hq U hu
  have hw0 := hH.le.trans hW
  obtain ⟨p, hr, hpq, hl, hh⟩ :=
    hU₀ U (hw.trans hu) k hk (hq.trans (pow_le_pow_left₀ hw0 hu A))
  exact ⟨p, hr, hpq, hl, hh.trans (add_le_add le_rfl hW)⟩

/-- Forget only the root predicate and recover the original RH-RED signature. -/
theorem prime_window (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k > 1, M ^ k ≤ W ^ A → ∀ U ∈ Set.Icc W (W ^ A),
      ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  filter_upwards [uniform_prime_root_window M A hM] with W hw k hk hq U hu
  obtain ⟨p, hr, hpq, hl, hh⟩ := hw k hk (by simpa only [Nat.cast_pow] using hq) U hu.1
  exact ⟨p, hr.1, hpq, hl.le, hh⟩

end RHRedPrimeRoot
