import HLChan.Spine.ChanEndpoints

/-!
# Uniform removal of prime powers and the short initial interval

For each shift the total von Mangoldt weight of its nonprime entries
is at most ψ(2x) − θ(2x). This keeps the weight of the exceptional
factor and bounds only the remaining factors by logarithms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood.ChanEndpoints

private def nonprimeMass (m : ℕ) : ℝ :=
  if ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0

private theorem nonprimeMass_nonneg (m : ℕ) : 0 ≤ nonprimeMass m := by
  unfold nonprimeMass
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

private theorem shifted_mass {x h : ℕ} (hh : h < x) :
    (∑ n ∈ Finset.Icc 1 x, nonprimeMass (n + 1 + h)) ≤
      Chebyshev.psi ((2 * x : ℕ) : ℝ) - Chebyshev.theta ((2 * x : ℕ) : ℝ) := by
  let g (n : ℕ) := n + 1 + h
  have hinj : Function.Injective g := by
    intro i j hij
    change i + 1 + h = j + 1 + h at hij
    omega
  have hsub : (Finset.Icc 1 x).image g ⊆ Finset.Ioc 0 (2 * x) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, hn'⟩ := Finset.mem_Icc.mp hn
    rw [Finset.mem_Ioc]
    unfold g
    omega
  calc
    _ = ∑ m ∈ (Finset.Icc 1 x).image g, nonprimeMass m := by
      rw [Finset.sum_image hinj.injOn]
    _ ≤ ∑ m ∈ Finset.Ioc 0 (2 * x), nonprimeMass m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => nonprimeMass_nonneg m)
    _ = _ := by
      simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
        Finset.sum_filter, nonprimeMass]

private theorem short_mass (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, if n ≤ cut x then (1 : ℝ) else 0) ≤
      Real.sqrt ((2 * x : ℕ) : ℝ) := by
  have hsub : (Finset.Icc 1 x).filter (fun n => n ≤ cut x) ⊆ Finset.Icc 1 (cut x) := by
    intro n hn
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hle⟩
  have hc := Finset.card_le_card hsub
  rw [show (Finset.Icc 1 (cut x)).card = cut x by simp [Nat.card_Icc]] at hc
  rw [← Finset.sum_filter (fun n => n ≤ cut x) (fun _ => (1 : ℝ)),
    Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ (cut x : ℝ) := by exact_mod_cast hc
    _ ≤ _ := Real.nat_sqrt_le_real_sqrt

private theorem shifted_product (s : Finset ℕ) (n : ℕ) :
    (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1) =
      ∏ h ∈ s, ArithmeticFunction.vonMangoldt (n + 1 + h) := by
  have hinj : Function.Injective (fun h : ℕ => (⟨1, h⟩ : AffineForm)) := by
    intro i j hij
    exact congrArg AffineForm.intercept hij
  change (∏ L ∈ s.image (fun h => (⟨1, h⟩ : AffineForm)),
    ArithmeticFunction.vonMangoldt (L.eval (n + 1))) = _
  rw [Finset.prod_image hinj.injOn]
  simp only [AffineForm.eval, one_mul]

/-- Every entry is at most 2x, so a composite entry has a small factor. -/
private theorem prime_of_rough {x n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range x) (hn : 1 ≤ n) (hnx : n ≤ x)
    (hr : cut x < (tupleProduct s n).minFac) {h : ℕ} (hh : h ∈ s) :
    (n + 1 + h).Prime := by
  by_contra hnp
  have hhx := Finset.mem_range.mp (hs hh)
  have hp := Nat.minFac_prime (show n + 1 + h ≠ 1 by omega)
  have hd : n + 1 + h ∣ tupleProduct s n :=
    Finset.dvd_prod_of_mem (fun i => n + 1 + i) hh
  have hle : (n + 1 + h).minFac ≤ cut x :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hnp).trans (by omega))
  exact (not_le.mpr hr) ((Nat.minFac_le_of_dvd hp.two_le
    (dvd_trans (Nat.minFac_dvd _) hd)).trans hle)

/-- Beyond the initial interval a small prime divisor witnesses a nonprime entry. -/
private theorem nonprime_of_small_factor {x n : ℕ} {s : Finset ℕ}
    (hs : s.Nonempty) (hn : cut x < n) (hr : (tupleProduct s n).minFac ≤ cut x) :
    ∃ h ∈ s, ¬ (n + 1 + h).Prime := by
  have hne : tupleProduct s n ≠ 1 := by
    obtain ⟨h, hh⟩ := hs
    have hd : n + 1 + h ∣ tupleProduct s n :=
      Finset.dvd_prod_of_mem (fun i => n + 1 + i) hh
    intro he
    rw [he] at hd
    have := Nat.le_of_dvd Nat.one_pos hd
    omega
  have hp := Nat.minFac_prime hne
  obtain ⟨h, hh, hd⟩ := (hp.prime.dvd_finsetProd_iff (S := s)
    (fun i => n + 1 + i)).mp (Nat.minFac_dvd (tupleProduct s n))
  refine ⟨h, hh, ?_⟩
  intro hpr
  have hle := (Nat.minFac_le_of_dvd hp.two_le hd).trans hr
  rw [hpr.minFac_eq] at hle
  omega

private theorem rough_pointwise {x n k : ℕ} {s : Finset ℕ} {L : ℝ}
    (hs : s ⊆ Finset.range x) (hc : s.card = k) (hne : s.Nonempty)
    (hn : n ∈ Finset.Icc 1 x) (hL : 1 ≤ L) (hl : Real.log ((2 * x : ℕ) : ℝ) ≤ L) :
    |(ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1) - roughWeight s x n| ≤
      ((if n ≤ cut x then (1 : ℝ) else 0) + ∑ h ∈ s, nonprimeMass (n + 1 + h)) * L ^ k := by
  let f (h : ℕ) := ArithmeticFunction.vonMangoldt (n + 1 + h)
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
  have hf (h : ℕ) : 0 ≤ f h := ArithmeticFunction.vonMangoldt_nonneg
  have hprod : 0 ≤ ∏ h ∈ s, f h := Finset.prod_nonneg (fun h _ => hf h)
  have hsum : 0 ≤ ∑ h ∈ s, nonprimeMass (n + 1 + h) :=
    Finset.sum_nonneg (fun _ _ => nonprimeMass_nonneg _)
  have hpow : 0 ≤ L ^ k := pow_nonneg (zero_le_one.trans hL) _
  have hbound (t : Finset ℕ) (ht : t ⊆ s) : (∏ h ∈ t, f h) ≤ L ^ k := by
    calc
      _ ≤ ∏ _h ∈ t, L := by
        apply Finset.prod_le_prod (fun h _ => hf h)
        intro h hh
        have hhx := Finset.mem_range.mp (hs (ht hh))
        have hle : n + 1 + h ≤ 2 * x := by omega
        have hle' : ((n + 1 + h : ℕ) : ℝ) ≤ ((2 * x : ℕ) : ℝ) := by exact_mod_cast hle
        exact (ArithmeticFunction.vonMangoldt_le_log (n := n + 1 + h)).trans
          ((Real.log_le_log (by positivity) hle').trans hl)
      _ = L ^ t.card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ hL ((Finset.card_le_card ht).trans_eq hc)
  rw [shifted_product]
  change |(∏ h ∈ s, f h) - roughWeight s x n| ≤ _
  by_cases hz : cut x < n
  · rw [if_neg (not_le.mpr hz), zero_add]
    by_cases hr : cut x < (tupleProduct s n).minFac
    · have heq : (∏ h ∈ s, f h) = roughWeight s x n := by
        rw [roughWeight, if_pos hr, mul_one, weight, if_pos hz]
        exact Finset.prod_congr rfl fun _ hh =>
          ArithmeticFunction.vonMangoldt_apply_prime (prime_of_rough hs hn1 hnx hr hh)
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg hsum hpow
    · obtain ⟨h, hh, hnp⟩ := nonprime_of_small_factor hne hz (le_of_not_gt hr)
      have hsingle : f h ≤ ∑ i ∈ s, nonprimeMass (n + 1 + i) := by
        calc
          f h = nonprimeMass (n + 1 + h) := by rw [nonprimeMass, if_pos hnp]
          _ ≤ _ := Finset.single_le_sum (f := fun i => nonprimeMass (n + 1 + i))
            (fun _ _ => nonprimeMass_nonneg _) hh
      rw [roughWeight, if_neg hr, mul_zero, sub_zero, abs_of_nonneg hprod,
        ← Finset.mul_prod_erase s f hh]
      exact mul_le_mul hsingle (hbound (s.erase h) (Finset.erase_subset h s))
        (Finset.prod_nonneg (fun i _ => hf i)) hsum
  · rw [if_pos (le_of_not_gt hz), roughWeight, weight, if_neg hz, zero_mul,
      sub_zero, abs_of_nonneg hprod]
    exact (hbound s (fun _ h => h)).trans
      (le_mul_of_one_le_left hpow (le_add_of_nonneg_right hsum))

private theorem rough_finite {x k : ℕ} {s : Finset ℕ} {L C : ℝ}
    (hs : s ⊆ Finset.range x) (hc : s.card = k) (hne : s.Nonempty)
    (hL : 1 ≤ L) (hl : Real.log ((2 * x : ℕ) : ℝ) ≤ L)
    (hC : ∀ t : ℝ, Chebyshev.psi t - Chebyshev.theta t ≤ C * Real.sqrt t) :
    |(∑ n ∈ Finset.Icc 1 x, (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1)) -
      (∑ n ∈ Finset.Icc 1 x, roughWeight s x n)| ≤
        (1 + (k : ℝ) * C) * Real.sqrt ((2 * x : ℕ) : ℝ) * L ^ k := by
  let R := Real.sqrt ((2 * x : ℕ) : ℝ)
  have hmass : (∑ n ∈ Finset.Icc 1 x, ∑ h ∈ s, nonprimeMass (n + 1 + h)) ≤
      (k : ℝ) * (C * R) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _h ∈ s, C * R := by
        refine Finset.sum_le_sum fun h hh => ?_
        exact (shifted_mass (Finset.mem_range.mp (hs hh))).trans (hC _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 x, ((if n ≤ cut x then (1 : ℝ) else 0) +
        ∑ h ∈ s, nonprimeMass (n + 1 + h)) * L ^ k :=
      Finset.sum_le_sum fun _ hn => rough_pointwise hs hc hne hn hL hl
    _ ≤ (R + (k : ℝ) * (C * R)) * L ^ k := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add (short_mass x) hmass)
        (pow_nonneg (zero_le_one.trans hL) _)
    _ = _ := by unfold R; ring

/-- A fixed constant times any fixed power of the logarithm fits in x^ε. -/
theorem absorb_log_power (k : ℕ) (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, D * Real.log (x : ℝ) ^ k ≤ (x : ℝ) ^ ε := by
  have ho : ∀ᶠ t : ℝ in atTop, ‖D * Real.log t ^ (k : ℝ)‖ ≤ 1 * ‖t ^ ε‖ :=
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) he).const_mul_left D).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho] with x hx
  rw [Real.rpow_natCast, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) ε), Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans hx

/-- The threshold depends only on k and ε, uniformly over all shifts below x. -/
theorem rough_uniform (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s : Finset ℕ, s ⊆ Finset.range x → s.card = k →
      |(∑ n ∈ Finset.Icc 1 x, (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1)) -
        (∑ n ∈ Finset.Icc 1 x, roughWeight s x n)| ≤ (x : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := (1 + (k : ℝ) * C) * Real.sqrt 2 * (2 : ℝ) ^ k
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually_ge_atTop 1,
    absorb_log_power k D he] with x hx hl hD
  intro s hs hc
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hL : 1 ≤ 2 * Real.log (x : ℝ) := by linarith
  have hu : Real.log ((2 * x : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    linarith only [Real.log_le_log (by norm_num) hx2]
  refine (rough_finite hs hc hne hL hu hC).trans ?_
  calc
    _ = Real.sqrt (x : ℝ) * (D * Real.log (x : ℝ) ^ k) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      unfold D
      ring
    _ ≤ Real.sqrt (x : ℝ) * (x : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_add hx0]

end MasterPackage.HardyLittlewood.ChanEndpoints
