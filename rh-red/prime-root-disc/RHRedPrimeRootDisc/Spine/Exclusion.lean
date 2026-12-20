import RHRedPrimeRootDisc.Spine.Series
import RHRedPrimeRoot.Spine.Predecessor

/-!
For a modulus divisible by 210, the possible prime predecessors account
for at most 64/175 of the scale. Higher prime powers cost at most 1/35
uniformly on the logarithmic range of moduli.
-/

namespace RHRedPrimeRootDisc
open Filter Finset RHRedWeakPNT PrimeSeedAdmissibility

private theorem totient_210 {q : ℕ} (he : 210 ∣ q) :
    (q.totient : ℝ) ≤ (8 / 35 : ℝ) * (q : ℝ) := by
  have hbase : Nat.totient 210 = 48 := by
    change Nat.totient (2 * (3 * (5 * 7))) = 48
    rw [Nat.totient_mul (show Nat.Coprime 2 (3 * (5 * 7)) by decide),
      Nat.totient_mul (show Nat.Coprime 3 (5 * 7) by decide),
      Nat.totient_mul (show Nat.Coprime 5 7 by decide),
      Nat.totient_two, Nat.totient_prime (show Nat.Prime 3 by decide),
      Nat.totient_prime (show Nat.Prime 5 by decide),
      Nat.totient_prime (show Nat.Prime 7 by decide)] <;> norm_num
  have hmul : ∀ k : ℕ, (k * 210).totient ≤ k * 48 := by
    refine induction_on_primes (motive := fun k => (k * 210).totient ≤ k * 48)
      (by simp) (by simp [hbase]) ?_
    intro p a hp ha
    rw [Nat.mul_assoc p a 210, Nat.mul_assoc p a 48]
    refine le_trans ?_ (Nat.mul_le_mul_left p ha)
    by_cases hd : p ∣ a * 210
    · exact (Nat.totient_mul_of_prime_of_dvd hp hd).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  obtain ⟨k, rfl⟩ := he
  rw [Nat.mul_comm 210 k]
  have hk : ((k * 210 : ℕ).totient : ℝ) ≤ (k : ℝ) * 48 := by
    exact_mod_cast hmul k
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hk]

private theorem log_power_small (m : ℕ) :
    ∀ᶠ y : ℝ in atTop, Real.log y ^ m ≤ y := by
  have ht := (isLittleO_log_rpow_rpow_atTop (m : ℝ)
    (show (0 : ℝ) < 1 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with y h hy
  simpa only [Real.rpow_natCast, Real.rpow_one, one_mul,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hy) m),
    Real.norm_of_nonneg (zero_le_one.trans hy)] using h

-- Adapted from RHRedPrimeRoot.Spine.Counting at 337e7d7f.
-- Both root variants split the primes at the same threshold.
/-- Split the primes at an arbitrary threshold z. Those above z each
contribute at least log z to θ, and there are at most z below it. -/
private theorem counting_split {u z : ℝ} (hu : 0 ≤ u) (hz : 1 ≤ z) :
    (Nat.primeCounting ⌊u⌋₊ : ℝ) * Real.log z ≤ Real.log 4 * u + z * Real.log z := by
  let S := Nat.primesLE ⌊u⌋₊
  have hc : ((S.filter (fun p : ℕ => (p : ℝ) ≤ z)).card : ℝ) ≤ z := by
    refine le_trans ?_ (Nat.floor_le (zero_le_one.trans hz))
    apply Nat.cast_le.mpr
    rw [show ⌊z⌋₊ = (Icc 1 ⌊z⌋₊).card by simp]
    refine card_le_card fun p hp => ?_
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, Nat.le_floor h⟩
  calc
    _ = ∑ _p ∈ S, Real.log z := by simp [S]
    _ ≤ ∑ p ∈ S, (Real.log p + if (p : ℝ) ≤ z then Real.log z else 0) := by
      refine sum_le_sum fun p _ => ?_
      split_ifs with h
      · exact le_add_of_nonneg_left (Real.log_natCast_nonneg p)
      · rw [add_zero]
        exact Real.log_le_log (zero_lt_one.trans_le hz) (le_of_not_ge h)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      have h := Chebyshev.theta_le_log4_mul_x hu
      rw [Chebyshev.theta_eq_sum_primesLE] at h
      exact add_le_add h (mul_le_mul_of_nonneg_right hc (Real.log_nonneg hz))

/-- The split at y^(15/16) works for the entire range of moduli.
The small-prime error absorbs q at once, without an integral estimate for π. -/
private theorem predecessor_budget (A : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 1 < q → 210 ∣ q → (q : ℝ) ≤ Real.log y ^ A →
      (q : ℝ) ^ 2 ≤ y ∧
      (q.totient : ℝ) * ((Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y) ≤
        (64 : ℝ) / 175 * y := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((A + 1 : ℕ) : ℝ)
    (show (0 : ℝ) < 1 / 16 by norm_num)).bound (show (0 : ℝ) < 1 / 10 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), log_power_small (A * 2), ht]
    with y hy hsmall hs q hq he hA
  have hy0 := zero_lt_one.trans hy
  have hl := Real.log_pos hy
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hq)
  rw [pow_mul] at hsmall
  refine ⟨(pow_le_pow_left₀ hq0.le hA 2).trans hsmall, ?_⟩
  let z := y ^ (15 / 16 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hy.le (by norm_num)
  have hz0 := zero_le_one.trans hz
  have hp : Real.log y ^ (A + 1) ≤ 1 / 10 * y ^ (1 / 16 : ℝ) := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl.le (A + 1)),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le (1 / 16 : ℝ))] using hs
  have hzlog : Real.log z ≤ Real.log y :=
    Real.log_le_log (zero_lt_one.trans_le hz) (Real.rpow_le_self_of_one_le hy.le (by norm_num))
  have he' : z * Real.log z ≤ 1 / 10 * (y / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq0, mul_assoc]
    calc
      _ ≤ z * (Real.log y ^ A * Real.log y) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul hzlog hA hq0.le hl.le).trans_eq (mul_comm _ _)) hz0
      _ ≤ z * (1 / 10 * y ^ (1 / 16 : ℝ)) := by
        rw [← pow_succ]
        exact mul_le_mul_of_nonneg_left hp hz0
      _ = _ := by
        unfold z
        rw [mul_left_comm, ← Real.rpow_add hy0, show (15 / 16 + 1 / 16 : ℝ) = 1 by norm_num,
          Real.rpow_one]
  have hu := div_nonneg hy0.le hq0.le
  have hlog4 : Real.log 4 ≤ 7 / 5 := by
    rw [Real.log_four_eq]
    linarith only [Real.log_two_lt_d9]
  have hcount := (counting_split hu hz).trans (add_le_add (mul_le_mul_of_nonneg_right hlog4 hu) he')
  unfold z at hcount
  rw [Real.log_rpow hy0] at hcount
  let P : ℝ := Nat.primeCounting ⌊y / q⌋₊
  have hweight : P * Real.log y ≤ (8 / 5 : ℝ) * (y / q) := by
    unfold P
    linarith only [hcount]
  calc
    _ ≤ ((8 / 35 : ℝ) * (q : ℝ)) * (8 / 5 * (y / q)) :=
      mul_le_mul (totient_210 he) hweight
        (mul_nonneg (Nat.cast_nonneg _) hl.le) (by positivity)
    _ = _ := by field_simp <;> ring

open Real
open ArithmeticFunction hiding log

private theorem prime_range (n : ℕ) :
    (Iic n).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [mem_filter, mem_Iic, mem_Icc]
  exact ⟨fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- This bound has no dependence on the progression. -/
private theorem primePowerError (q a : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ psiAP q a x - thetaAP q a x ∧
      psiAP q a x - thetaAP q a x ≤ 2 * √x * Real.log x := by
  have heq : psiAP q a x - thetaAP q a x =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), if n % q = a then Λ n else 0 := by
    unfold psiAP thetaAP
    rw [prime_range, sum_filter, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · simp [hn, vonMangoldt_apply_prime hn]
    · simp [hn]
  have hn : 0 ≤ psiAP q a x - thetaAP q a x := by
    rw [heq]
    exact sum_nonneg fun n _ => by
      split_ifs
      · exact vonMangoldt_nonneg
      · exact le_rfl
  refine ⟨hn, ?_⟩
  rw [heq]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ from by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega]
  exact sum_le_sum fun n _ => by
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg

private theorem negligiblePrimePowers (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A * (2 * √x * Real.log x) ≤ ε / 2 * x := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((A + 1 : ℕ) : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show 0 < ε / 4 by positivity)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with x he hx
  have hlog := Real.log_nonneg hx
  have hp : Real.log x ^ (A + 1) ≤ ε / 4 * √x := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg
      (pow_nonneg hlog (A + 1)), Real.norm_of_nonneg (Real.sqrt_nonneg x)] using he
  calc
    _ = 2 * √x * Real.log x ^ (A + 1) := by rw [pow_succ]; ring
    _ ≤ 2 * √x * (ε / 4 * √x) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ε / 2 * x := by
      rw [show 2 * √x * (ε / 4 * √x) = ε / 2 * (√x) ^ 2 by ring,
        Real.sq_sqrt (by linarith : 0 ≤ x)]

private theorem mass_bound (q : ℕ) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, coeff q n) ≤
      (q.totient : ℝ) * (thetaAP q 1 y - thetaAP q 1 x) +
      (q.totient : ℝ) * (2 * √y * Real.log y) := by
  have prefix_sum (u : ℝ) :
      ∑ n ∈ Ioc 0 ⌊u⌋₊, coeff q n = (q.totient : ℝ) * psiAP q 1 u := by
    have hI : Ioc 0 ⌊u⌋₊ = Icc 1 ⌊u⌋₊ := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hI, psiAP, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [coeff, mul_ite, mul_zero]
  have hsum := Finset.sum_Ioc_consecutive (coeff q) (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono hxy)
  rw [prefix_sum x, prefix_sum y] at hsum
  have hdiff : psiAP q 1 y - psiAP q 1 x ≤ thetaAP q 1 y - thetaAP q 1 x +
      2 * √y * Real.log y := by
    have hx' : 1 ≤ x := by linarith
    linarith only [(primePowerError q 1 hx').1, (primePowerError q 1 (hx'.trans hxy)).2]
  have hmul := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg q.totient)
  rw [mul_sub, mul_add] at hmul
  linarith only [hsum, hmul]

private theorem large_theta (B : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, (q : ℝ) ≤ Real.log y ^ B →
      ∀ x : ℝ, 2 ≤ x → x ≤ y →
      2 / 5 * y < (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, coeff q n) →
      64 / 175 * y < (q.totient : ℝ) * (thetaAP q 1 y - thetaAP q 1 x) := by
  filter_upwards [negligiblePrimePowers B (show (0 : ℝ) < 2 / 35 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with y hpower hy q hq x hx hxy hmass
  have hφ : (q.totient : ℝ) ≤ Real.log y ^ B :=
    (Nat.cast_le.mpr (Nat.totient_le q)).trans hq
  have hlog := Real.log_nonneg hy
  have hcost := (mul_le_mul_of_nonneg_right hφ
    (by positivity : 0 ≤ 2 * √y * Real.log y)).trans hpower
  linarith only [hmass, mass_bound q hx hxy, hcost, hy]

private theorem prime_of_theta_lt {q : ℕ} (hq : 1 < q) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (ht : thetaAP q 1 x < thetaAP q 1 y) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  by_contra hn
  apply ht.ne
  unfold thetaAP
  apply sum_subset
  · intro p hp
    obtain ⟨hp', hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp').trans (Nat.floor_mono hxy)), hpr⟩
  · intro p hp hnot
    obtain ⟨hp', hpr⟩ := mem_filter.mp hp
    by_cases he : p % q = 1
    · exfalso
      apply hn
      refine ⟨p, hpr, ?_, ?_, (Nat.le_floor_iff (hx.trans hxy)).mp (mem_Iic.mp hp')⟩
      · simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq] using he
      · exact lt_of_not_ge fun hpx =>
          hnot (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hx).mpr hpx), hpr⟩)
    · exact if_neg he

/-- Mass in an interval forces a prime in the residue class. -/
theorem prime_of_mass (B : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ q : ℕ, 1 < q → (q : ℝ) ≤ Real.log y ^ B →
      ∀ x : ℝ, 2 ≤ x → x ≤ y →
      2 / 5 * y < (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, coeff q n) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  filter_upwards [large_theta B] with y ht q hq hB x hx hxy hmass
  apply prime_of_theta_lt hq (by linarith : 0 ≤ x) hxy
  by_contra! hle
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _) (sub_nonpos.mpr hle)
  linarith only [hn, ht q hB x hx hxy hmass, hx, hxy]

/-- At multiples of 210 the same mass forces a prime with no predecessor. -/
theorem root_of_mass (B : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ q : ℕ, 1 < q → 210 ∣ q → (q : ℝ) ≤ Real.log y ^ B →
      ∀ x : ℝ, 2 ≤ x → x ≤ y →
      2 / 5 * y < (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, coeff q n) →
      ∃ p : ℕ, PrimeSeedAdmissibility.IsPrimeRoot p ∧ p ≡ 1 [MOD q] ∧
        x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  filter_upwards [large_theta B, predecessor_budget B]
    with y ht hp q hq he hB x hx hxy hmass
  obtain ⟨hq2, hcost⟩ := hp q hq he hB
  by_contra hn
  have hd : thetaAP q 1 y - thetaAP q 1 x ≤
      (Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y := by
    linarith only [RHRedPrimeRoot.theta_no_root hq hx hxy hq2 hn]
  exact (ht q hB x hx hxy hmass).not_ge
    ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q.totient)).trans hcost)

end RHRedPrimeRootDisc
