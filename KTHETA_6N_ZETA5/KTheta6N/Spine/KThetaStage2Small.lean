import KTheta6N.Spine.KTHETA_WEIGHT5_REPRODUCIBLE_CLOSURE

/-! # Exact small-prime arithmetic preparation

This file adds no external project imports. It proves the finite
prime-power counting estimate and a uniform bound for the primes dividing
24. The final assembly explicitly assumes the remaining coefficient-to-
content comparison and the leading prime-mass estimate.
-/

namespace KTheta.Stage2.SmallCore

open Filter
open scoped BigOperators

noncomputable section

def primeWindow (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun p : ℕ => p.Prime ∧ 108*p ≤ n)

theorem prime_of_mem_window {n p : ℕ} (h : p ∈ primeWindow n) : p.Prime :=
  (Finset.mem_filter.mp h).2.1

theorem cut_of_mem_window {n p : ℕ} (h : p ∈ primeWindow n) : 108*p ≤ n :=
  (Finset.mem_filter.mp h).2.2

def thetaWindow (n : ℕ) : ℝ :=
  ∑ p ∈ primeWindow n, Real.log (p : ℝ)

theorem primeWindow_eq (n : ℕ) :
    primeWindow n = (Finset.Icc 0 (n/108)).filter Nat.Prime := by
  classical
  ext p
  simp only [primeWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hpn, hprime, hcut⟩
    exact ⟨⟨Nat.zero_le p, by omega⟩, hprime⟩
  · rintro ⟨⟨_, hcut⟩, hprime⟩
    exact ⟨by omega, hprime, by omega⟩

theorem thetaWindow_eq (n : ℕ) :
    thetaWindow n = Chebyshev.theta ((n/108 : ℕ) : ℝ) := by
  rw [thetaWindow, primeWindow_eq, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]

def logarithmicMass (n : ℕ) : ℝ :=
  ∑ p ∈ primeWindow n, (Nat.log p (34*n+2) : ℝ)*Real.log (p : ℝ)

def exceptionalMass (n : ℕ) : ℝ :=
  ∑ p ∈ primeWindow n, (padicValNat p 24 : ℝ)*Real.log (p : ℝ)

def localCost (n p : ℕ) : ℕ :=
  36*n*Nat.log p (34*n+2) + 6*n*padicValNat p 24

theorem cost_sum (n : ℕ) :
    (∑ p ∈ primeWindow n, (localCost n p : ℝ)*Real.log (p : ℝ)) =
      36*(n : ℝ)*logarithmicMass n + 6*(n : ℝ)*exceptionalMass n := by
  unfold logarithmicMass exceptionalMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold localCost
  push_cast
  ring

/-- Every prime power counted by Nat.log fits below M. -/
theorem prime_log_product_le {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) :
    (Nat.log p M : ℝ)*Real.log (p : ℝ) ≤ Real.log (M : ℝ) := by
  have h := Nat.pow_log_le_self p (show M ≠ 0 by omega)
  have hcast : ((p^Nat.log p M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.log_pow]
  push_cast at hcast
  exact Real.log_le_log (pow_pos hp0 _) hcast

/-- A second counted prime power forces p²≤M; only that range needs
the logarithmic error term. -/
theorem prime_log_count_le {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) :
    (Nat.log p M : ℝ)*Real.log (p : ℝ) ≤
      Real.log (p : ℝ) + if p*p ≤ M then Real.log (M : ℝ) else 0 := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  by_cases hs : p*p ≤ M
  · rw [if_pos hs]
    linarith only [prime_log_product_le hp hM, hlog]
  · rw [if_neg hs, add_zero]
    have hlt : M < p^2 := by rw [sq]; omega
    have hdegree : Nat.log p M ≤ 1 :=
      Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (show M ≠ 0 by omega) hlt)
    have hd : (Nat.log p M : ℝ) ≤ 1 := by exact_mod_cast hdegree
    simpa using mul_le_mul_of_nonneg_right hd hlog

/-- An explicit finite error bound, with no prime number theorem assumed. -/
theorem logarithmicMass_le (n : ℕ) :
    logarithmicMass n ≤ thetaWindow n +
      (Nat.sqrt (34*n+2) : ℝ)*Real.log (34*n+2 : ℕ) := by
  classical
  let M : ℕ := 34*n+2
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hnonneg : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hpoint : logarithmicMass n ≤ thetaWindow n +
      ∑ p ∈ primeWindow n, (if p*p ≤ M then Real.log (M : ℝ) else 0) := by
    dsimp only [logarithmicMass, thetaWindow]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    exact prime_log_count_le (prime_of_mem_window hp) hM
  have hsub : (primeWindow n).filter (fun p : ℕ => p*p ≤ M) ⊆
      Finset.Icc 1 (Nat.sqrt M) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpwin, hs⟩
    exact Finset.mem_Icc.mpr ⟨(prime_of_mem_window hpwin).pos, Nat.le_sqrt.mpr hs⟩
  have hcard : ((primeWindow n).filter (fun p : ℕ => p*p ≤ M)).card ≤ Nat.sqrt M := by
    have hc := Finset.card_le_card hsub
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc
  have herror :
      (∑ p ∈ primeWindow n, (if p*p ≤ M then Real.log (M : ℝ) else 0)) ≤
        (Nat.sqrt M : ℝ)*Real.log (M : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnonneg
  exact hpoint.trans (by linarith only [herror])

/-- The fixed factor 24 creates only a uniformly bounded prime sum. -/
theorem exceptionalMass_le (n : ℕ) :
    exceptionalMass n ≤ 24*Real.log (24 : ℝ) := by
  classical
  let S := (primeWindow n).filter (fun p : ℕ => p ≤ 24)
  let f : ℕ → ℝ := fun p => (padicValNat p 24 : ℝ)*Real.log (p : ℝ)
  have hzero : ∀ p ∈ primeWindow n, p ∉ S → f p = 0 := by
    intro p hp hnot
    have hp24 : ¬ p ≤ 24 := by
      intro hle
      exact hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
    have hndvd : ¬ p ∣ 24 := by
      intro hd
      exact hp24 (Nat.le_of_dvd (by norm_num) hd)
    simp only [f, padicValNat.eq_zero_of_not_dvd hndvd, Nat.cast_zero, zero_mul]
  have hsum : exceptionalMass n = ∑ p ∈ S, f p := by
    exact (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
  have heach : ∀ p ∈ S, f p ≤ Real.log (24 : ℝ) := by
    intro p hp
    have hprime := prime_of_mem_window (Finset.mem_filter.mp hp).1
    letI : Fact p.Prime := ⟨hprime⟩
    have hpow : p^padicValNat p 24 ∣ 24 := pow_padicValNat_dvd
    have hle : p^padicValNat p 24 ≤ 24 := Nat.le_of_dvd (by norm_num) hpow
    have hR : (p : ℝ)^padicValNat p 24 ≤ 24 := by exact_mod_cast hle
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    dsimp only [f]
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hp0 _) hR
  have hcard : S.card ≤ 24 := by
    calc
      S.card ≤ (Finset.Icc 1 24).card := Finset.card_le_card (by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hw, h24⟩
        exact Finset.mem_Icc.mpr ⟨(prime_of_mem_window hw).pos, h24⟩)
      _ = 24 := by norm_num
  rw [hsum]
  calc
    (∑ p ∈ S, f p) ≤ ∑ _p ∈ S, Real.log (24 : ℝ) := Finset.sum_le_sum heach
    _ = (S.card : ℝ)*Real.log (24 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 24*Real.log (24 : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by norm_num))

theorem exceptionalMass_sublinear (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, exceptionalMass n ≤ δ*(n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((24*Real.log (24 : ℝ))/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : 24*Real.log (24 : ℝ) ≤ δ*(n : ℝ) := by
    have hdiv : (24*Real.log (24 : ℝ))/δ ≤ (n : ℝ) := hN.trans hnR
    have hh := (div_le_iff₀ hδ).mp hdiv
    nlinarith only [hh]
  exact (exceptionalMass_le n).trans hbound

/-- Coefficientwise local valuation bounds still need to be transported
to this exact content inequality. This hypothesis is displayed at the
small-rate endpoint rather than encoded as an axiom. -/
def ContentCostBound : Prop :=
  ∀ᶠ n : ℕ in atTop,
    -(∑ p ∈ primeWindow n, (localCost n p : ℝ)*Real.log (p : ℝ)) ≤
      Ledger.small n (Family.contentQ n)

def PrimeMassUpper : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    logarithmicMass n ≤ (1/108 + δ)*(n : ℝ)

theorem small_rate_of_content_and_prime_mass
    (content : ContentCostBound) (pnt : PrimeMassUpper) :
    RateLower (fun n => Ledger.small n (Family.contentQ n)) (-(1/3 : ℝ)) := by
  intro ε hε
  let δ : ℝ := ε/42
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [content, pnt δ hδ, exceptionalMass_sublinear δ hδ]
    with n hsum hlog h24
  rw [cost_sum] at hsum
  have h1 := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 36*(n : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left h24 (show (0 : ℝ) ≤ 6*(n : ℝ) by positivity)
  dsimp [δ] at h1 h2
  nlinarith only [h1,h2,hsum]

end
end KTheta.Stage2.SmallCore
