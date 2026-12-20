import RHRedPrimeRootDisc.Spine.Series
import RHRedPrimeRoot.Spine.Root

/-!
Direct exclusion on the coefficient interval. The only split separates
primes from higher prime powers in the selected residue class.
-/

namespace RHRedDiscNext
open Filter Finset RHRedPrimeRootDisc PrimeSeedAdmissibility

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

/-- A single logarithmic cutoff pays for the modulus, small predecessors,
and all higher prime powers. Before totient normalization, the two latter
weights together cost at most (8/5) y/q. -/
private theorem combined_budget (A : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 1 < q → 210 ∣ q → (q : ℝ) ≤ Real.log y ^ A →
      (q : ℝ) ^ 2 ≤ y ∧
      (q.totient : ℝ) * ((Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y +
        2 * Real.sqrt y * Real.log y) ≤ (64 : ℝ) / 175 * y := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((A + 1 : ℕ) : ℝ)
    (show (0 : ℝ) < 1 / 16 by norm_num)).bound (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)), ht]
    with y hy hlog hs q hq he hA
  have hy0 := zero_lt_one.trans hy
  have hl := Real.log_pos hy
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hq)
  have hp : Real.log y ^ (A + 1) ≤ 1 / 32 * y ^ (1 / 16 : ℝ) := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl.le (A + 1)),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le (1 / 16 : ℝ))] using hs
  have hsq : (q : ℝ) ≤ Real.sqrt y := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.log y ^ (A + 1) := hA.trans (pow_le_pow_right₀ hlog (Nat.le_succ A))
      _ ≤ 1 / 32 * y ^ (1 / 16 : ℝ) := hp
      _ ≤ y ^ (1 / 16 : ℝ) := mul_le_of_le_one_left (by positivity) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num)
  refine ⟨(pow_le_pow_left₀ hq0.le hsq 2).trans_eq (Real.sq_sqrt hy0.le), ?_⟩
  let z := y ^ (15 / 16 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hy.le (by norm_num)
  have hz0 := zero_le_one.trans hz
  have herr : z * Real.log y ≤ 1 / 32 * (y / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq0, mul_assoc]
    calc
      _ ≤ z * (Real.log y * Real.log y ^ A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hl.le) hz0
      _ ≤ z * (1 / 32 * y ^ (1 / 16 : ℝ)) := by
        rw [← pow_succ']
        exact mul_le_mul_of_nonneg_left hp hz0
      _ = _ := by
        unfold z
        rw [mul_left_comm, ← Real.rpow_add hy0, show (15 / 16 + 1 / 16 : ℝ) = 1 by norm_num,
          Real.rpow_one]
  have hu := div_nonneg hy0.le hq0.le
  have hlog4 : Real.log 4 ≤ 7 / 5 := by
    rw [Real.log_four_eq]
    linarith only [Real.log_two_lt_d9]
  have hzlog : Real.log z ≤ Real.log y :=
    Real.log_le_log (zero_lt_one.trans_le hz) (Real.rpow_le_self_of_one_le hy.le (by norm_num))
  have hsqrt : Real.sqrt y ≤ z := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num : (1 / 2 : ℝ) ≤ 15 / 16)
  have hc := (counting_split hu hz).trans (add_le_add (mul_le_mul_of_nonneg_right hlog4 hu)
    ((mul_le_mul_of_nonneg_left hzlog hz0).trans herr))
  have hpp := (mul_le_mul_of_nonneg_right hsqrt hl.le).trans herr
  unfold z at hc
  rw [Real.log_rpow hy0] at hc
  have hw : (Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y +
      2 * Real.sqrt y * Real.log y ≤ 8 / 5 * (y / q) := by
    linarith only [hc, hpp, hu]
  calc
    _ ≤ ((8 / 35 : ℝ) * (q : ℝ)) * (8 / 5 * (y / q)) :=
      mul_le_mul (totient_210 he) hw (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

open Real
open ArithmeticFunction hiding log

private theorem predecessor_le {p q r : ℕ} {y : ℝ} (hq : 1 < q)
    (hq2 : (q : ℝ) ^ 2 ≤ y) (hp3 : 3 ≤ p) (hpq : p ≡ 1 [MOD q])
    (hpy : (p : ℝ) ≤ y) (hr : r.Prime) (hr3 : 3 ≤ r) (hst : primeStep r = p) :
    (r : ℝ) ≤ y / q := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  apply (le_div_iff₀ hqR).mpr
  by_cases hd : r ∣ q
  · have hrq : (r : ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_dvd hq0 hd)
    exact (mul_le_mul_of_nonneg_right hrq hqR.le).trans (by simpa only [pow_two] using hq2)
  · have hrp : r ∣ p - 1 := by
      rw [← hst]
      exact primeStep_pred_dvd hr hr3
    have hprod : r * q ∣ p - 1 :=
      (hr.coprime_iff_not_dvd.mpr hd).mul_dvd_of_dvd_of_dvd hrp hpq.symm.dvd'
    have hnat : r * q ≤ p :=
      (Nat.le_of_dvd (by omega : 0 < p - 1) hprod).trans (Nat.sub_le _ _)
    exact (show (r : ℝ) * q ≤ (p : ℝ) by exact_mod_cast hnat).trans hpy

/-- Every prime contribution comes from an image of a prime up to y/q.
The remaining terms are bounded by all higher prime powers up to y. -/
private theorem mass_bound_no_root {q : ℕ} (hq : 1 < q) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hq2 : (q : ℝ) ^ 2 ≤ y)
    (hn : ¬ ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, coeff q n) ≤
      (q.totient : ℝ) * ((Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y +
      2 * √y * Real.log y) := by
  have hy : 1 ≤ y := one_le_two.trans (hx.trans hxy)
  have hy0 := zero_le_one.trans hy
  let E := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n % q = 1)
  have hsum : (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, coeff q n) =
      (q.totient : ℝ) * ∑ n ∈ E, Λ n := by
    simp only [E, sum_filter, mul_sum, coeff, mul_ite, mul_zero]
  have hcover : E.filter Nat.Prime ⊆ (Nat.primesLE ⌊y / q⌋₊).image primeStep := by
    intro p hp
    obtain ⟨hpE, hpr⟩ := mem_filter.mp hp
    obtain ⟨hpI, hmod⟩ := mem_filter.mp hpE
    obtain ⟨hleft, hright⟩ := mem_Ioc.mp hpI
    have hxp := Nat.lt_of_floor_lt hleft
    have hpy := (Nat.le_floor_iff hy0).mp hright
    have hp2 : 2 < p := by exact_mod_cast (hx.trans_lt hxp)
    have hp3 : 3 ≤ p := by omega
    have hpq : p ≡ 1 [MOD q] := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq] using hmod
    have hpred : ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ primeStep r = p := by
      by_contra hb
      exact hn ⟨p, ⟨hpr, hp3, hb⟩, hpq, hxp, hpy⟩
    obtain ⟨r, hr, hr3, hst⟩ := hpred
    refine mem_image.mpr ⟨r, Nat.mem_primesLE.mpr ⟨?_, hr⟩, hst⟩
    exact (Nat.le_floor_iff (div_nonneg hy0 (Nat.cast_nonneg q))).mpr
      (predecessor_le hq hq2 hp3 hpq hpy hr hr3 hst)
  have hcard : (E.filter Nat.Prime).card ≤ Nat.primeCounting ⌊y / q⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (card_le_card hcover).trans card_image_le
  rw [hsum, ← sum_filter_add_sum_filter_not E Nat.Prime]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
  · calc
      _ ≤ ∑ _p ∈ E.filter Nat.Prime, Real.log y := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp, hpr⟩ := mem_filter.mp hp
        have hpy := (Nat.le_floor_iff hy0).mp (mem_Ioc.mp (mem_filter.mp hp).1).2
        rw [vonMangoldt_apply_prime hpr]
        exact Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hpy
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.log_nonneg hy)
  · refine le_trans ?_ (Chebyshev.psi_sub_theta_le hy)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    refine filter_subset_filter _ ?_
    intro n hn'
    obtain ⟨hl, hr⟩ := mem_Ioc.mp (mem_filter.mp hn').1
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hl, hr⟩

/-- For moduli divisible by 210, mass above 2y/5 forces a prime with no predecessor. -/
theorem root_of_mass (B : ℕ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ q : ℕ, 1 < q → 210 ∣ q → (q : ℝ) ≤ Real.log y ^ B →
      ∀ x : ℝ, 2 ≤ x → x ≤ y →
      2 / 5 * y < (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, coeff q n) →
      ∃ p : ℕ, PrimeSeedAdmissibility.IsPrimeRoot p ∧ p ≡ 1 [MOD q] ∧
        x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  filter_upwards [combined_budget B] with y hp q hq he hB x hx hxy hmass
  obtain ⟨hq2, hcost⟩ := hp q hq he hB
  by_contra hn
  have h := (mass_bound_no_root hq hx hxy hq2 hn).trans hcost
  linarith only [hmass, h, hx, hxy]

end RHRedDiscNext
