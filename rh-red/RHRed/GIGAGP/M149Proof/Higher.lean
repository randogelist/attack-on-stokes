import RHRed.GIGAGP.M149Proof.ForwardExtra
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
M149, higher prime powers.

The largest power of a prime up to n is either already accounted for at
ceil(n/2) or gives a carry in the central binomial coefficient. This gives
the sharp elementary Chebyshev bound. The Costa-Pereira inequality
in Mathlib handles the exponents with just the roots of orders 2, 3 and 5.
Abel summation puts back the linear weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace GPArithmetic.M149
open Finset Real MeasureTheory

private theorem covers_lcm (n m : ℕ) (hn : 2 ≤ n) (hm : m = (n+1)/2) :
    Nat.lcmUpto n ∣ (n.choose m) * Nat.lcmUpto m := by
  have hmn : m ≤ n := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n)
    (mul_ne_zero (Nat.choose_ne_zero hmn) (Nat.lcmUpto_ne_zero m))]
  intro p hp
  rw [Nat.factorization_lcmUpto n hp, Nat.factorization_mul
    (Nat.choose_ne_zero hmn) (Nat.lcmUpto_ne_zero m),
    Finsupp.add_apply, Nat.factorization_lcmUpto m hp]
  by_cases h : p ^ (p.log n) ≤ m
  · exact (Nat.le_log_of_pow_le hp.one_lt h).trans (Nat.le_add_left _ _)
  have he : 0 < p.log n := by
    by_contra! h0
    rw [show p.log n = 0 by omega, pow_zero] at h
    omega
  have hpow := Nat.pow_log_le_self p (by omega : n ≠ 0)
  have hk : p.log n - 1 ≤ p.log m := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hh := Nat.mul_le_mul_left (p ^ (p.log n - 1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel he] at hh
    omega
  have hb : 0 < (n.choose m).factorization p := by
    rw [Nat.factorization_choose hp hmn (Nat.lt_succ_self _), Finset.card_pos]
    refine ⟨p.log n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨he, Nat.lt_succ_self _⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (by omega : m < p^(p.log n)),
      Nat.mod_eq_of_lt (by omega : n-m < p^(p.log n))]
    omega
  omega

theorem lcmUpto_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · let m := (n+1)/2
      have hmn : m < n := by unfold m; omega
      have hb : n.choose m ≤ 2 ^ (n-1) := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
          Nat.choose_succ_le_two_pow (n-1) m
      calc
        _ ≤ (n.choose m) * Nat.lcmUpto m :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos hmn.le) (Nat.lcmUpto_pos _))
            (covers_lcm n m hn rfl)
        _ ≤ 2^(n-1) * 4^m := Nat.mul_le_mul hb (ih m hmn)
        _ ≤ 4^n := by
          rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
        simp [Nat.lcmUpto]

theorem psi_sharp {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ 1.387 * x := by
  have hlog : Real.log 4 ≤ 1.387 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hp : (0 : ℝ) < ↑(Nat.lcmUpto ⌊x⌋₊) := by exact_mod_cast Nat.lcmUpto_pos _
  refine (Real.log_le_log hp (Nat.cast_le.mpr (lcmUpto_le_four_pow _))).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_comm]
  exact mul_le_mul hlog (Nat.floor_le hx) (Nat.cast_nonneg _) (by norm_num)

/-- A bound for the unsmoothed contribution of all nonprime prime powers. -/
theorem psi_minus_theta {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      1.387 * x ^ (1 / 2 : ℝ) + 3.5 * x ^ (1 / 3 : ℝ) := by
  by_cases hx1 : x ≤ 1
  · rw [Chebyshev.psi_eq_zero_of_le_one hx1, Chebyshev.theta_eq_zero_of_le_one hx1, sub_zero]
    positivity
  have hdecr : x ^ ((5 : ℝ)⁻¹) ≤ x ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge hx1).le (by norm_num)
  rw [one_div, one_div]
  linarith only [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x,
    psi_sharp (Real.rpow_nonneg hx ((2 : ℝ)⁻¹)),
    psi_sharp (Real.rpow_nonneg hx ((3 : ℝ)⁻¹)),
    psi_sharp (Real.rpow_nonneg hx ((5 : ℝ)⁻¹)), hdecr,
    Real.rpow_nonneg hx ((3 : ℝ)⁻¹)]

def nonprimeWeight (n : ℕ) : ℝ :=
  if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0

theorem nonprimeWeight_sum (x : ℝ) :
    ∑ i ∈ Finset.Icc 0 ⌊x⌋₊, nonprimeWeight i =
      Chebyshev.psi x - Chebyshev.theta x := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
  have hset : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_insert (by simp : 0 ∉ Finset.Ioc 0 ⌊x⌋₊)]
  simp [nonprimeWeight]

theorem powerTail_le_weight (q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    powerTail q y ≤ ∑ i ∈ Finset.Icc 0 ⌊y⌋₊, (y - i) * nonprimeWeight i := by
  let S : Finset (Σ _ : ℕ, ℕ) := ((Icc 2 ⌊y⌋₊).filter Nat.Prime).sigma fun p =>
    (Icc 2 ⌊y⌋₊).filter (fun k => p ^ k ≡ 1 [MOD q])
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 ^ x.2
  let T := S.filter fun x => f x ≤ ⌊y⌋₊
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
    max (y - (x.1 : ℝ)^x.2) 0 * Real.log (x.1 : ℝ)
  let W := fun i : ℕ => (y - (i : ℝ)) * nonprimeWeight i
  have hs (x) (hx : x ∈ T) : x.1.Prime ∧ 2 ≤ x.2 ∧ f x ≤ ⌊y⌋₊ := by
    simp only [T, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hx
    exact ⟨hx.1.1.2, hx.1.2.1.1, hx.2⟩
  have hi : Set.InjOn f (↑T : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨p,k⟩ hp ⟨a,b⟩ ha h
    obtain ⟨hp',hk,_⟩ := hs _ hp
    obtain ⟨ha',hb,_⟩ := hs _ ha
    change 2 ≤ k at hk
    change 2 ≤ b at hb
    obtain ⟨rfl,rfl⟩ := Nat.Prime.pow_inj' (show p.Prime from hp')
      (show a.Prime from ha') (by omega : k ≠ 0) (by omega : b ≠ 0) h
    rfl
  have hsub : T.image f ⊆ Icc 0 ⌊y⌋₊ := by
    intro i hi'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi'
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (hs _ hx).2.2⟩
  unfold powerTail
  rw [Finset.sum_sigma']
  calc
    _ = ∑ x ∈ T, w x := by
      symm
      change ∑ x ∈ T, w x = ∑ x ∈ S, w x
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      have hbad : ¬ f x ≤ ⌊y⌋₊ := fun he => hnot (Finset.mem_filter.mpr ⟨hx,he⟩)
      have hlt : y < ↑(f x) := lt_of_not_ge (fun he => hbad (Nat.le_floor he))
      unfold f at hlt
      rw [Nat.cast_pow] at hlt
      unfold w
      rw [max_eq_right (sub_nonpos.mpr hlt.le), zero_mul]
    _ = ∑ i ∈ T.image f, W i := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hp,hk,hle⟩ := hs _ hx
      have hyx : (f x : ℝ) ≤ y := (Nat.le_floor_iff hy).mp hle
      unfold f at hyx
      rw [Nat.cast_pow] at hyx
      unfold W f nonprimeWeight w
      rw [if_pos (Nat.Prime.not_prime_pow hk), ArithmeticFunction.vonMangoldt_apply_pow
        (by omega : x.2 ≠ 0), ArithmeticFunction.vonMangoldt_apply_prime hp,
        Nat.cast_pow, max_eq_left (sub_nonneg.mpr hyx)]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi' _ => ?_
      refine mul_nonneg (sub_nonneg.mpr ((Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hi').2)) ?_
      unfold nonprimeWeight
      split
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl

theorem powerTail_le_integral (q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    powerTail q y ≤ ∫ t in (0 : ℝ)..y, Chebyshev.psi t - Chebyshev.theta t := by
  let f := fun t : ℝ => y - t
  have hd (t : ℝ) : HasDerivAt f (-1) t := by
    simpa [f] using (hasDerivAt_id' t).const_sub y
  have he : deriv f = (fun _ : ℝ => (-1 : ℝ)) := funext fun t => (hd t).deriv
  have hi : IntegrableOn (deriv f) (Set.Icc (0 : ℝ) y) := by
    rw [he]
    exact continuous_const.integrableOn_Icc
  have h := sum_mul_eq_sub_integral_mul nonprimeWeight (f := f) hy
    (fun t _ => (hd t).differentiableAt) hi
  rw [he] at h
  refine (powerTail_le_weight q hy).trans_eq ?_
  rw [intervalIntegral.integral_of_le hy]
  simpa only [f, sub_self, zero_mul, zero_sub, neg_one_mul, nonprimeWeight_sum,
    MeasureTheory.integral_neg, neg_neg] using h

theorem higherPowerBound : HigherPowerBound := by
  intro q _ y hy
  have hp : 0 < y := by linarith
  have h1 : IntervalIntegrable (fun x : ℝ => 1.387 * x ^ (1 / 2 : ℝ)) volume 0 y :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => 3.5 * x ^ (1 / 3 : ℝ)) volume 0 y :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3))).intervalIntegrable _ _
  refine (powerTail_le_integral q hp.le).trans ?_
  calc
    _ ≤ ∫ t in (0 : ℝ)..y, 1.387 * t ^ (1 / 2 : ℝ) + 3.5 * t ^ (1 / 3 : ℝ) :=
      intervalIntegral.integral_mono_on hp.le
        (Chebyshev.psi_mono.intervalIntegrable.sub Chebyshev.theta_mono.intervalIntegrable)
        (h1.add h2) (fun _ ht => psi_minus_theta ht.1)
    _ = _ := by
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num : (-1 : ℝ) < 1 / 2)),
        integral_rpow (.inl (by norm_num : (-1 : ℝ) < 1 / 3)),
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0),
        Real.zero_rpow (by norm_num : (1 / 3 : ℝ) + 1 ≠ 0), mass, Real.sqrt_eq_rpow]
      have hfour : y ^ ((1 / 3 : ℝ) + 1) = y ^ ((1 / 2 : ℝ) + 1) * y ^ (-(1 : ℝ)/6) := by
        rw [← Real.rpow_add hp]
        norm_num
      rw [hfour, Real.rpow_add hp (1/2) 1, Real.rpow_one]
      ring

#print axioms higherPowerBound

end GPArithmetic.M149
end
