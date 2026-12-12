import KTheta6N.Spine.KThetaStage2High
import KTheta6N.Spine.KThetaStage2Middle
import KTheta6N.Spine.KThetaStage2Positive
import KTheta6N.Spine.KThetaStage3Content
import KTheta6N.Spine.KThetaStage3PNT

/-!
High-prime progress beyond the Stage 2 aggregate-error interface.

The seven-strip prime sum is now unconditional, using the separately
packaged PNT proof. Exact finite weighted sums are connected to that limit.
Pointwise signed content-exponent bounds, with a fixed error per prime,
imply the actual high Ledger rate. The compact determinant-to-content
pointwise bounds remain explicit in `PointwiseContentBound`.

No numerical probe, new axiom, or native decision procedure is used here.
This source has not been run through Lean locally.
-/

namespace KTheta.Stage3.High

open Finset Filter Topology
open scoped BigOperators

noncomputable section

open KTheta.Stage2High

/-- The arithmetic charge of a selected subset of one nonzero square class. -/
def classCharge (a : ℤ) (j k : ℕ) : ℤ :=
  (k : ℤ) * a + (k : ℤ) * ((k : ℤ) - 1) - 5 * (min k j : ℕ)

/-- Uniform protected-class inequality, including the empty high class. -/
theorem protected_class_bound (j k : ℕ) (hj : j ≤ 3) (hk : k ≤ j + 1) :
    -2 * (j : ℤ) ≤ classCharge (4 - (j : ℤ)) j k := by
  interval_cases j <;> interval_cases k <;> norm_num [classCharge]

/-- The unprotected class with at least one high pole. The isolated low pair
is deliberately excluded; its better bound requires the exact cancellation. -/
theorem unprotected_class_bound (j k : ℕ) (hj0 : 1 ≤ j) (hj : j ≤ 4)
    (hk : k ≤ j + 2) :
    -7 * (j : ℤ) ≤ classCharge (-1 - (j : ℤ)) j k := by
  interval_cases j <;> interval_cases k <;> norm_num [classCharge]

theorem protected_one_high (k : ℕ) (hk : k ≤ 2) :
    -2 ≤ classCharge 3 1 k := by
  interval_cases k <;> norm_num [classCharge]

theorem protected_two_high (k : ℕ) (hk : k ≤ 3) :
    -4 ≤ classCharge 2 2 k := by
  interval_cases k <;> norm_num [classCharge]

theorem unprotected_one_high (k : ℕ) (hk : k ≤ 3) :
    -7 ≤ classCharge (-2) 1 k := by
  interval_cases k <;> norm_num [classCharge]

theorem unprotected_two_high (k : ℕ) (hk : k ≤ 4) :
    -14 ≤ classCharge (-3) 2 k := by
  interval_cases k <;> norm_num [classCharge]

/-- Summing classwise bounds does not require a total-cardinality constraint. -/
theorem sum_class_bounds {ι : Type*} (s : Finset ι)
    (charge lower : ι → ℤ) (h : ∀ i ∈ s, lower i ≤ charge i) :
    ∑ i ∈ s, lower i ≤ ∑ i ∈ s, charge i := Finset.sum_le_sum h

theorem cPrime_nonneg (p : ℕ) : 0 ≤ cPrime p := by
  unfold cPrime
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_rfl

theorem theta_nonneg (x : ℝ) : 0 ≤ Chebyshev.theta x := by
  rw [theta_eq_sum_cPrime]
  exact Finset.sum_nonneg fun p _ => cPrime_nonneg p

private theorem theta_eq_Ioc (x : ℝ) :
    Chebyshev.theta x = ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊, cPrime p := by
  rw [theta_eq_sum_cPrime]
  symm
  apply Finset.sum_subset
  · intro p hp
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Ioc.mp hp).2⟩
  · intro p hp hnot
    have hp0 : p = 0 := by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hp hnot
      omega
    subst p
    norm_num [cPrime]

/-- The exact zeroth weighted prime moment on a half-open interval. -/
theorem theta_difference (a b : ℝ) (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, cPrime p := by
  rw [theta_eq_Ioc, theta_eq_Ioc]
  have h := Finset.sum_Ioc_consecutive cPrime (Nat.zero_le ⌊a⌋₊)
    (Nat.floor_le_floor hab)
  linarith

def stripWindow (s : KTheta.High.Strip) (n : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊(n : ℝ) * (s.left : ℝ)⌋₊ ⌊(n : ℝ) * (s.right : ℝ)⌋₊

def stripSum (s : KTheta.High.Strip) (n : ℕ) : ℝ :=
  ∑ p ∈ stripWindow s n,
    ((s.slope : ℝ) * (p : ℝ) + (s.intercept : ℝ) * (n : ℝ)) * cPrime p

/-- A finite identity, not an asymptotic identification of two profiles. -/
theorem stripSum_eq (s : KTheta.High.Strip) (n : ℕ) (hn : n ≠ 0)
    (hab : (s.left : ℝ) ≤ s.right) :
    stripSum s n = stripAverage s (n : ℝ) * (n : ℝ)^2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hinterval : (n : ℝ) * (s.left : ℝ) ≤ (n : ℝ) * (s.right : ℝ) :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  have hs : stripSum s n =
      (s.slope : ℝ) * wsum ((n : ℝ) * (s.left : ℝ)) ((n : ℝ) * (s.right : ℝ)) +
      (s.intercept : ℝ) * (n : ℝ) *
        (Chebyshev.theta ((n : ℝ) * (s.right : ℝ)) -
          Chebyshev.theta ((n : ℝ) * (s.left : ℝ))) := by
    rw [theta_difference _ _ hinterval]
    unfold stripSum stripWindow wsum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hs, stripAverage]
  field_simp [hnR] <;> ring

def listSum (ss : List KTheta.High.Strip) (n : ℕ) : ℝ :=
  (ss.map fun s => stripSum s n).sum

theorem listSum_eq (ss : List KTheta.High.Strip) (n : ℕ) (hn : n ≠ 0)
    (hss : ∀ s ∈ ss, (s.left : ℝ) ≤ s.right) :
    listSum ss n = stripListAverage ss (n : ℝ) * (n : ℝ)^2 := by
  revert hss
  induction ss with
  | nil => intro hss; simp [listSum, stripListAverage]
  | cons s ss ih =>
    intro hss
    have hs := hss s (List.mem_cons_self ..)
    have hr := ih (fun t ht => hss t (List.mem_cons_of_mem _ ht))
    change stripSum s n + listSum ss n =
      (stripAverage s (n : ℝ) + stripListAverage ss (n : ℝ)) * (n : ℝ)^2
    rw [stripSum_eq s n hn hs, hr]
    ring

theorem pieces_bounds (s : KTheta.High.Strip) (hs : s ∈ KTheta.High.pieces) :
    (3 : ℝ) ≤ s.left ∧ (s.left : ℝ) < s.right ∧ (s.right : ℝ) ≤ 12 := by
  simp only [KTheta.High.pieces, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def window (n : ℕ) : Finset ℕ := Finset.Ioc (3*n) (12*n)

theorem stripWindow_subset (s : KTheta.High.Strip) (n : ℕ)
    (hs : s ∈ KTheta.High.pieces) : stripWindow s n ⊆ window n := by
  have hb := pieces_bounds s hs
  have h3 : ⌊(n : ℝ) * 3⌋₊ = 3*n := by
    rw [show (n : ℝ) * 3 = ((3*n : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have h12 : ⌊(n : ℝ) * 12⌋₊ = 12*n := by
    rw [show (n : ℝ) * 12 = ((12*n : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have hl := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hb.1 (by positivity : 0 ≤ (n : ℝ)))
  have hr := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hb.2.2 (by positivity : 0 ≤ (n : ℝ)))
  rw [h3] at hl
  rw [h12] at hr
  intro p hp
  have hp' := Finset.mem_Ioc.mp hp
  exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hl hp'.1, hp'.2.trans hr⟩

def stripWeight (s : KTheta.High.Strip) (n p : ℕ) : ℝ :=
  if p ∈ stripWindow s n then
    (s.slope : ℝ) * (p : ℝ) + (s.intercept : ℝ) * (n : ℝ) else 0

def profileWeight (n p : ℕ) : ℝ :=
  (KTheta.High.pieces.map fun s => stripWeight s n p).sum

private theorem stripWeight_sum (s : KTheta.High.Strip) (n : ℕ)
    (hs : s ∈ KTheta.High.pieces) :
    (∑ p ∈ window n, stripWeight s n p * cPrime p) = stripSum s n := by
  have he : (∑ p ∈ stripWindow s n, stripWeight s n p * cPrime p) =
      ∑ p ∈ window n, stripWeight s n p * cPrime p := by
    apply Finset.sum_subset (stripWindow_subset s n hs)
    intro p _ hp
    simp [stripWeight, hp]
  rw [← he]
  unfold stripSum
  apply Finset.sum_congr rfl
  intro p hp
  simp only [stripWeight, if_pos hp]

/-- The exact discrete affine profile underlying the seven prime strips. -/
theorem profile_sum_eq (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ window n, profileWeight n p * cPrime p) =
      stripListAverage KTheta.High.pieces (n : ℝ) * (n : ℝ)^2 := by
  have hlist (ss : List KTheta.High.Strip)
      (hss : ∀ s ∈ ss, s ∈ KTheta.High.pieces) :
      (∑ p ∈ window n, (ss.map fun s => stripWeight s n p).sum * cPrime p) =
        listSum ss n := by
    revert hss
    induction ss with
    | nil => intro hss; simp [listSum]
    | cons s ss ih =>
      intro hss
      have hs := hss s (List.mem_cons_self ..)
      have hr := ih (fun t ht => hss t (List.mem_cons_of_mem _ ht))
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [stripWeight_sum s n hs, hr]
      rfl
  unfold profileWeight
  rw [hlist _ (fun _ h => h)]
  apply listSum_eq _ n hn
  intro s hs
  exact (pieces_bounds s hs).2.1.le

/-- This prime-profile limit has no PNT hypothesis. -/
theorem seven_prime_strips :
    Tendsto (fun n : ℕ => stripListAverage KTheta.High.pieces (n : ℝ)) atTop
      (𝓝 (-(145/4 : ℝ))) :=
  KTheta.Stage2High.seven_prime_strips KTheta.Stage3.pnt

theorem profile_rate :
    RateLower
      (fun n : ℕ => stripListAverage KTheta.High.pieces (n : ℝ) * (n : ℝ)^2)
      (-(145/4 : ℝ)) := by
  intro ε hε
  have hev := seven_prime_strips.eventually
    (Ioi_mem_nhds (by linarith : -(145/4 : ℝ) - ε < -(145/4 : ℝ)))
  filter_upwards [hev] with n hn
  exact mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)

theorem theta_twelve_linear :
    ∀ᶠ n : ℕ in atTop, Chebyshev.theta (12 * (n : ℝ)) ≤ 24 * (n : ℝ) := by
  have ht := KTheta.Stage2High.theta_eventually_close KTheta.Stage3.pnt (by norm_num : (0:ℝ) < 1)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => 12 * (n : ℝ)) atTop atTop :=
    hcast.const_mul_atTop (by norm_num)
  filter_upwards [hm.eventually ht] with n hn
  have hh := (abs_le.mp hn).2
  nlinarith

def contentExponent (q : ℚ) (p : ℕ) : ℝ :=
  (q.num.natAbs.factorization p : ℝ) - (q.den.factorization p : ℝ)

/-- Extra high prime divisors of the content numerator need not fit in the
profile window. Their nonnegative contributions can be retained safely. -/
theorem ledger_high_finite_lower (q : ℚ) (n : ℕ) (t : Finset ℕ) (b : ℕ → ℝ)
    (ht : ∀ p ∈ t, 3*n < p)
    (hlocal : ∀ p ∈ t, b p ≤ contentExponent q p)
    (htail : ∀ p, 3*n < p → p ∉ t → 0 ≤ contentExponent q p) :
    ∑ p ∈ t, b p * Real.log (p : ℝ) ≤ Ledger.high n q := by
  classical
  let sn := q.num.natAbs.factorization.support.filter (fun p => 3*n < p)
  let sd := q.den.factorization.support.filter (fun p => 3*n < p)
  let s := t ∪ (sn ∪ sd)
  have hsub : t ⊆ s := by intro p hp; exact Finset.mem_union_left _ hp
  have hhigh : ∀ p ∈ s, 3*n < p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ht p hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_filter.mp hp).2
      · exact (Finset.mem_filter.mp hp).2
  have hn : sn ⊆ s := by
    intro p hp
    exact Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have hd : sd ⊆ s := by
    intro p hp
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have hb : ∀ p ∈ s, (if p ∈ t then b p else 0) ≤ contentExponent q p := by
    intro p hp
    split_ifs with hpt
    · exact hlocal p hpt
    · exact htail p (hhigh p hp) hpt
  have h := KTheta.Stage2High.ledger_high_lower q n s
    (fun p => if p ∈ t then b p else 0) hhigh hn hd hb
  have he : (∑ p ∈ t, b p * Real.log (p : ℝ)) =
      ∑ p ∈ s, (if p ∈ t then b p else 0) * Real.log (p : ℝ) := by
    calc
      _ = ∑ p ∈ t, (if p ∈ t then b p else 0) * Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [if_pos hp]
      _ = _ := by
        apply Finset.sum_subset hsub
        intro p _ hp
        simp only [if_neg hp, zero_mul]
  exact he.trans_le h

/-- The remaining local theorem is finite arithmetic at each prime.
For composite p the displayed factorization exponents are zero, and the
left side is zero. The tail condition allows arbitrary numerator primes. -/
def PointwiseContentBound (C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∀ p ∈ window n,
      (if p.Prime then profileWeight n p - C else 0) ≤
        contentExponent (Family.contentQ n) p) ∧
    (∀ p, 12*n < p → 0 ≤ contentExponent (Family.contentQ n) p)

theorem profile_ledger_lower (n : ℕ) (hn : n ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ p ∈ window n,
      (if p.Prime then profileWeight n p - C else 0) ≤
        contentExponent (Family.contentQ n) p)
    (htail : ∀ p, 12*n < p → 0 ≤ contentExponent (Family.contentQ n) p) :
    stripListAverage KTheta.High.pieces (n : ℝ) * (n : ℝ)^2 -
      C * Chebyshev.theta (12 * (n : ℝ)) ≤ Ledger.high n (Family.contentQ n) := by
  have h := ledger_high_finite_lower (Family.contentQ n) n (window n)
    (fun p => if p.Prime then profileWeight n p - C else 0)
    (fun p hp => (Finset.mem_Ioc.mp hp).1) hlocal (by
      intro p hp hpnot
      apply htail p
      simp only [window, Finset.mem_Ioc] at hpnot
      omega)
  have hs : (∑ p ∈ window n,
      (if p.Prime then profileWeight n p - C else 0) * Real.log (p : ℝ)) =
      stripListAverage KTheta.High.pieces (n : ℝ) * (n : ℝ)^2 -
        C * (Chebyshev.theta (12 * (n : ℝ)) - Chebyshev.theta (3 * (n : ℝ))) := by
    have hp : ∀ p : ℕ, (if p.Prime then profileWeight n p - C else 0) * Real.log (p : ℝ) =
        profileWeight n p * cPrime p - C * cPrime p := by
      intro p
      by_cases hpp : p.Prime <;> simp [cPrime, hpp] <;> ring
    have ht : (∑ p ∈ window n, cPrime p) =
        Chebyshev.theta (12 * (n : ℝ)) - Chebyshev.theta (3 * (n : ℝ)) := by
      have htheta := theta_difference (((3*n : ℕ) : ℝ)) (((12*n : ℕ) : ℝ)) (by
        exact_mod_cast (show 3*n ≤ 12*n by omega))
      simp only [Nat.floor_natCast] at htheta
      simpa only [window, Nat.cast_mul, Nat.cast_ofNat] using htheta.symm
    simp_rw [hp]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, profile_sum_eq n hn, ht]
  rw [hs] at h
  have hn0 := mul_nonneg hC (theta_nonneg (3 * (n : ℝ)))
  linarith

/-- PNT and all prime summation/error accounting have been discharged.
Only the compact determinant's explicit pointwise content bounds remain. -/
theorem high_rate_of_pointwise_content (C : ℝ) (hC : 0 ≤ C)
    (hlocal : PointwiseContentBound C) :
    RateLower (fun n => Ledger.high n (Family.contentQ n)) (-(145/4 : ℝ)) := by
  apply KTheta.Middle.rateLower_of_linear_error _ _ _ (24*C) profile_rate
  filter_upwards [hlocal, theta_twelve_linear, eventually_ge_atTop (1:ℕ)]
    with n hn ht hn1
  have hn0 : n ≠ 0 := by omega
  have hb := profile_ledger_lower n hn0 C hC hn.1 hn.2
  have he := mul_le_mul_of_nonneg_left ht hC
  nlinarith

/-- The exact remaining coefficientwise claim, including the integral
tail. An integer lower bound k may be chosen separately at every prime;
it must dominate the explicit affine profile up to the fixed error C. -/
def CoefficientProfileBound (C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3*n < p →
    ∃ k : ℤ,
      (if p ≤ 12*n then profileWeight n p - C else 0) ≤ (k : ℝ) ∧
      ∀ i, (Family.F n).coeff i = 0 ∨
        k ≤ padicValRat p ((Family.F n).coeff i)

/-- Positivity supplies the nonzero-polynomial hypothesis needed by the
content bridge; no separate nonvanishing assumption is added. -/
theorem compact_F_ne_zero (n : ℕ) : Family.F n ≠ 0 := by
  intro hz
  have hp := KTheta.Positive.rawValue_pos n
  simp [KTheta.rawValue, hz] at hp

theorem pointwise_content_of_coefficients (C : ℝ)
    (hcoeff : CoefficientProfileBound C) : PointwiseContentBound C := by
  filter_upwards [hcoeff] with n hn
  have hF := compact_F_ne_zero n
  constructor
  · intro p hp
    have hmem := Finset.mem_Ioc.mp hp
    by_cases hprime : p.Prime
    · letI : Fact p.Prime := ⟨hprime⟩
      obtain ⟨k, hk, hv⟩ := hn p hprime hmem.1
      rw [if_pos hmem.2] at hk
      rw [if_pos hprime]
      exact hk.trans (KTheta.Stage3.Content.contentQ_signed_lower_of_coefficients
        n p hF k hv)
    · simp only [if_neg hprime, contentExponent,
        Nat.factorization_eq_zero_of_not_prime _ hprime, Nat.cast_zero, sub_zero,
        le_refl]
  · intro p hp
    by_cases hprime : p.Prime
    · letI : Fact p.Prime := ⟨hprime⟩
      obtain ⟨k, hk, hv⟩ := hn p hprime (by omega)
      rw [if_neg (by omega : ¬ p ≤ 12*n)] at hk
      exact hk.trans (KTheta.Stage3.Content.contentQ_signed_lower_of_coefficients
        n p hF k hv)
    · simp only [contentExponent, Nat.factorization_eq_zero_of_not_prime _ hprime,
        Nat.cast_zero, sub_zero, le_refl]

/-- The actual high endpoint follows from coefficient inequalities only.
Its analytic number theory, signed content, and finite-support transitions
are proof bodies; the local compact determinant inequalities are explicit. -/
theorem high_rate_of_coefficient_profile (C : ℝ) (hC : 0 ≤ C)
    (hcoeff : CoefficientProfileBound C) :
    RateLower (fun n => Ledger.high n (Family.contentQ n)) (-(145/4 : ℝ)) :=
  high_rate_of_pointwise_content C hC (pointwise_content_of_coefficients C hcoeff)

end
end KTheta.Stage3.High
