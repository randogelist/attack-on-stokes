import M149.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.LSeries.Dirichlet

-- Adapted from randogelist/attack-on-stokes at 6ac9abf4c3a9a1275bb5db84644b0e14395722b7.

def M149.OpenStrip : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

-- Adapted from ZeroFormula.lean

/-!
The forward reduction from Dirichlet GRH to the grid estimate.

All open-strip zeros of each level-q character are indexed by their actual
complex values, with multiplicity given by analytic order. The primitive
explicit formula is written after summing over the inducing characters.
The omitted Euler factors have no zeros in this strip.

HadamardIdentity, CharacterEstimates and PerronEstimates are analytic or
arithmetic inputs. The critical-line estimate and combination of all error
terms are proved here.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace M149
noncomputable section
open Real Finset DirichletCharacter

/-- All characters and their open-strip zeros at level q. -/
def StripZero (q : ℕ) [NeZero q] :=
  {z : DirichletCharacter ℂ q × ℂ //
    0 < z.2.re ∧ z.2.re < 1 ∧ LFunction z.1 z.2 = 0}

variable {q : ℕ} [NeZero q]

def zeroLocation (z : StripZero q) : ℂ := z.val.2

def multiplicity (z : StripZero q) : ℕ :=
  analyticOrderNatAt (LFunction z.val.1) (zeroLocation z)

def hadamardWeight (z : StripZero q) : ℝ :=
  (multiplicity z : ℝ) * (2 * ((2 - zeroLocation z)⁻¹).re)

def zeroTerm (y : ℝ) (z : StripZero q) : ℝ :=
  (multiplicity z : ℝ) *
    (((y : ℂ) ^ (zeroLocation z + 1)) / (zeroLocation z * (zeroLocation z + 1))).re

/-- The factor 3 is the sharp elementary comparison at real ordinate 0. -/
theorem critical_weight {ρ : ℂ} (hρ : ρ.re = 1 / 2) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ ≤
      mass y * (2 * ((2 - ρ)⁻¹).re) := by
  have hp : 0 < ‖ρ‖ := lt_of_lt_of_le (by rw [hρ]; norm_num) (Complex.re_le_norm ρ)
  have hs : 0 < ‖ρ + 1‖ := lt_of_lt_of_le
    (by rw [Complex.add_re, hρ, Complex.one_re]; norm_num) (Complex.re_le_norm (ρ + 1))
  have hd : Complex.normSq (2 - ρ) = ‖ρ + 1‖ ^ 2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply, hρ]
    <;> ring
  have hb : ‖ρ + 1‖ ≤ 3 * ‖ρ‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    norm_num [Complex.normSq_apply, hρ]
    <;> nlinarith only [sq_nonneg ρ.im]
  have hm : ‖(y : ℂ) ^ (ρ + 1)‖ = mass y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.add_re, hρ, Complex.one_re,
      Real.rpow_add hy, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm, mass]
  have h2 : (2 - ρ).re = 3 / 2 := by norm_num [hρ]
  have h0 : 0 < mass y := by unfold mass; positivity
  rw [norm_div, hm, norm_mul, Complex.inv_re, h2, hd, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ mass y * ‖ρ + 1‖ by positivity)]

theorem zeroTerm_le (hg : OpenStrip) {y : ℝ} (hy : 0 < y)
    (z : StripZero q) : ‖zeroTerm y z‖ ≤ mass y * hadamardWeight z := by
  have hρ : (zeroLocation z).re = 1 / 2 :=
    hg q z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
  unfold zeroTerm hadamardWeight
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (multiplicity z))]
  rw [mul_left_comm (mass y)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (critical_weight hρ hy)) (Nat.cast_nonneg _)

/-- The conductor contribution uses the actual primitive conductor. -/
def conductorTotal (q : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, log χ.conductor

def primitiveSlope (q : ℕ) [NeZero q] : ℝ :=
  ∑ χ : DirichletCharacter ℂ q,
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    (deriv (LFunction χ.primitiveCharacter) 2 / LFunction χ.primitiveCharacter 2).re

/-- log π + γ, using the derivative of the gamma function at 1. -/
def gammaConstant : ℝ := log π - deriv Real.Gamma 1

def gammaMean (q : ℕ) : ℝ :=
  if q = 2 then gammaConstant else gammaConstant + log 2 - 1

/-- The averaged Hadamard identity at 2, including the parity average.
The zero kernel already incorporates the factor 2. -/
def HadamardIdentity : Prop :=
  ∀ (q : ℕ) [NeZero q], 2 ≤ q →
    HasSum (hadamardWeight (q := q))
      (3 + conductorTotal q - q.totient * gammaMean q + 2 * primitiveSlope q)

/-- Elementary gamma bound and the two Euler-product estimates at 2. -/
structure CharacterEstimates : Prop where
  gamma : 1.721 ≤ gammaConstant
  zeta : primitiveSlope 2 ≤ -0.5
  euler : ∀ (q : ℕ) [NeZero q], 3 ≤ q → primitiveSlope q ≤ 0

theorem conductorTotal_le (q : ℕ) [NeZero q] :
    conductorTotal q ≤ (q.totient - (1 : ℝ)) * log q := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have ht := Nat.totient_pos.mpr hq
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hle : ∀ χ : DirichletCharacter ℂ q, log χ.conductor ≤ log q := by
    intro χ
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (by exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level)
  unfold conductorTotal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
    DirichletCharacter.conductor_one, Nat.cast_one, Real.log_one, zero_add]
  refine (Finset.sum_le_sum (fun χ _ => hle χ)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, hc, Nat.cast_sub ht, Nat.cast_one]

theorem hadamardTotal_le (hc : CharacterEstimates) (hq : 2 ≤ q) :
    3 + conductorTotal q - q.totient * gammaMean q + 2 * primitiveSlope q ≤
      q.totient * zeroCost q := by
  by_cases h : q = 2
  · subst q
    have e := conductorTotal_le 2
    rw [Nat.totient_two, Nat.cast_one, sub_self, zero_mul] at e
    rw [gammaMean, zeroCost, if_pos rfl, if_pos rfl, Nat.totient_two, Nat.cast_one]
    linarith only [e, hc.gamma, hc.zeta]
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have u : 1.414 ≤ gammaMean q := by
    rw [gammaMean, if_neg h]
    linarith only [hc.gamma, Real.log_two_gt_d9]
  rw [zeroCost, if_neg h, mul_add, mul_div_cancel₀ _ hφ.ne']
  linarith only [conductorTotal_le q, mul_le_mul_of_nonneg_left u hφ.le, hc.euler q (by omega)]

theorem zeroSum_bound (hh : HadamardIdentity) (hc : CharacterEstimates)
    (hg : OpenStrip) (hq : 2 ≤ q) {y : ℝ} (hy : 0 < y) :
    |∑' z : StripZero q, zeroTerm y z| ≤ q.totient * (mass y * zeroCost q) := by
  have h := (hh q hq).mul_left (mass y)
  have hle := fun z : StripZero q => zeroTerm_le hg hy z
  have hz : Summable (fun z : StripZero q => zeroTerm y z) :=
    Summable.of_norm_bounded h.summable hle
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hz.norm).trans ((hz.norm.tsum_le_tsum hle h.summable).trans ?_)
  rw [h.tsum_eq]
  have hm : 0 ≤ mass y := by unfold mass; positivity
  linarith only [mul_le_mul_of_nonneg_left (hadamardTotal_le hc hq) hm]

/-- A character's real, once-integrated von Mangoldt sum. -/
def smoothCharacter {m : ℕ} (χ : DirichletCharacter ℂ m) (y : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊,
    (y - (n : ℝ)) * ArithmeticFunction.vonMangoldt n * (χ (n : ZMod m)).re

def levelTotal (q : ℕ) (y : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, smoothCharacter χ y

def primitiveTotal (q : ℕ) (y : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, smoothCharacter χ.primitiveCharacter y

/-- Every contributing prime power supported on q divides q^floor(log₂ y).
The logarithmic divisor identity controls their combined weight. -/
theorem bad_weight_bound (q : ℕ) [NeZero q] {y : ℝ} (hy : 8 ≤ y) :
    ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Coprime q), ArithmeticFunction.vonMangoldt n ≤
      log q / log 2 * log y := by
  let K := ⌊log y / log 2⌋₊
  let S := (Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Coprime q)
  have y0 : 0 ≤ y := by linarith
  have h2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have sub : S.filter IsPrimePow ⊆ (q ^ K).divisors := by
    intro n hn
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp hm
    have hd : p ∣ q := by
      by_contra hn
      exact hbad ((hp.coprime_iff_not_dvd.mpr hn).pow_left k)
    have hpow : (2 : ℝ) ^ k ≤ y := by
      have hh := (Nat.le_floor_iff y0).mp (Finset.mem_Icc.mp hm).2
      rw [Nat.cast_pow] at hh
      exact (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) k).trans hh
    have hK : k ≤ K := by
      apply Nat.le_floor
      rw [le_div_iff₀ h2, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow_of_dvd_of_le hd hK, by positivity⟩
  have he : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S.filter IsPrimePow, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hbad => ?_
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun h => hbad (Finset.mem_filter.mpr ⟨hn, h⟩))
  change ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ _
  rw [he]
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
  rw [ArithmeticFunction.vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
  have hK : (K : ℝ) ≤ log y / log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) h2.le)
  refine (mul_le_mul_of_nonneg_right hK (Real.log_natCast_nonneg q)).trans_eq ?_
  ring

private theorem imprimitive_single (χ : DirichletCharacter ℂ q) {y : ℝ} (hy : 8 ≤ y) :
    |smoothCharacter χ y - smoothCharacter χ.primitiveCharacter y| ≤
      y * (log q / log 2) * log y := by
  have y0 : 0 ≤ y := by linarith
  unfold smoothCharacter
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (bad_weight_bound q hy) y0
  rw [Finset.mul_sum, Finset.sum_filter, ← mul_assoc] at h
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  intro n hn
  by_cases hc : n.Coprime q
  · have e := χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime
    simp only [Int.cast_natCast] at e
    rw [e, sub_self, abs_zero, if_neg (not_not.mpr hc)]
  · have hn0 : χ (n : ZMod q) = 0 := by
      exact χ.map_nonunit (fun h => hc ((ZMod.isUnit_iff_coprime _ _).mp h))
    have hny := (Nat.le_floor_iff y0).mp (Finset.mem_Icc.mp hn).2
    have hw : 0 ≤ (y - n) * ArithmeticFunction.vonMangoldt n :=
      mul_nonneg (sub_nonneg.mpr hny) ArithmeticFunction.vonMangoldt_nonneg
    rw [if_pos hc, hn0, Complex.zero_re, mul_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg hw]
    refine (mul_le_of_le_one_right hw ((Complex.abs_re_le_norm _).trans
      (χ.primitiveCharacter.norm_le_one _))).trans ?_
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
      ArithmeticFunction.vonMangoldt_nonneg

theorem imprimitive_bound (q : ℕ) (hq : 2 ≤ q) {y : ℝ} (hy : 8 ≤ y) :
    |levelTotal q y - primitiveTotal q y| ≤ q.totient * (y * (log q / log 2) * log y) := by
  letI : NeZero q := ⟨by omega⟩
  unfold levelTotal primitiveTotal
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun χ _ => imprimitive_single χ hy)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

private def gridSupport (q : ℕ) (y : ℝ) :=
  (Icc 1 ⌊y⌋₊).filter (fun n => n ≡ 1 [MOD q])

private def gridWeight (y : ℝ) (n : ℕ) := (y - (n : ℝ)) * ArithmeticFunction.vonMangoldt n

private theorem level_orthogonality (q : ℕ) [NeZero q] (y : ℝ) :
    levelTotal q y = q.totient * ∑ n ∈ gridSupport q y, gridWeight y n := by
  unfold levelTotal smoothCharacter gridSupport
  rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.mul_sum, ← Complex.re_sum, DirichletCharacter.sum_characters_eq]
  have e : (n : ZMod q) = 1 ↔ n ≡ 1 [MOD q] := by
    simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff n 1 q
  unfold gridWeight
  by_cases h : n ≡ 1 [MOD q]
  · rw [if_pos (e.mpr h), if_pos h, Complex.natCast_re, mul_comm]
  · rw [if_neg (mt e.mp h), if_neg h, Complex.zero_re, mul_zero, mul_zero]

private theorem grid_primes (q t : ℕ) (hq : 2 ≤ q) :
    let y := (q : ℝ) * t + 1
    gridR q t = ∑ n ∈ (gridSupport q y).filter Nat.Prime, gridWeight y n := by
  intro y
  let S := (Icc 1 t).filter (fun j => (q * j + 1).Prime)
  let f := fun j : ℕ => q * j + 1
  have hq0 : 0 < q := by omega
  have hfloor : ⌊y⌋₊ = q * t + 1 := by
    have e : y = ((q * t + 1 : ℕ) : ℝ) := by unfold y; simp
    rw [e, Nat.floor_natCast]
  have hi : Set.InjOn f (↑S : Set ℕ) := by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel he)
  have he : (gridSupport q y).filter Nat.Prime = S.image f := by
    ext n
    simp only [gridSupport, hfloor, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,hm⟩,hp⟩
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h1).mp hm.symm
      have e : q*j+1 = n := by omega
      have hj1 : 1 ≤ j := by
        by_contra! h
        have hn := hp.two_le
        rw [show j = 0 by omega, mul_zero] at e
        omega
      exact ⟨j, ⟨⟨hj1, Nat.le_of_mul_le_mul_left (by omega : q*j ≤ q*t) hq0⟩,
        e.symm ▸ hp⟩, e⟩
    · rintro ⟨j,⟨⟨h1,h2⟩,hp⟩,rfl⟩
      refine ⟨⟨⟨by unfold f; omega, Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _⟩,
        Nat.ModEq.symm ?_⟩,hp⟩
      rw [Nat.modEq_iff_dvd' (show 1 ≤ f j by unfold f; omega)]
      simpa only [f, Nat.add_sub_cancel] using dvd_mul_right q j
  rw [he, Finset.sum_image hi]
  unfold gridR
  refine Finset.sum_congr rfl fun j hj => ?_
  have hp := (Finset.mem_filter.mp hj).2
  unfold gridWeight f y
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp

private theorem grid_powers (q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    powerTail q y = ∑ i ∈ (gridSupport q y).filter (fun i => ¬ i.Prime), gridWeight y i := by
  let S : Finset (Σ _ : ℕ, ℕ) := ((Icc 2 ⌊y⌋₊).filter Nat.Prime).sigma fun p =>
    (Icc 2 ⌊y⌋₊).filter (fun k => p ^ k ≡ 1 [MOD q])
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 ^ x.2
  let T := S.filter fun x => f x ≤ ⌊y⌋₊
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
    max (y - (x.1 : ℝ)^x.2) 0 * Real.log (x.1 : ℝ)
  have hs (x) (hx : x ∈ T) : x.1.Prime ∧ 2 ≤ x.2 ∧ f x ≤ ⌊y⌋₊ ∧ f x ≡ 1 [MOD q] := by
    simp only [T, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hx
    exact ⟨hx.1.1.2, hx.1.2.1.1, hx.2, hx.1.2.2⟩
  have hi : Set.InjOn f (↑T : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨p,k⟩ hp ⟨a,b⟩ ha h
    obtain ⟨hp',hk,_⟩ := hs _ hp
    obtain ⟨ha',hb,_⟩ := hs _ ha
    change 2 ≤ k at hk
    change 2 ≤ b at hb
    obtain ⟨rfl,rfl⟩ := Nat.Prime.pow_inj' (show p.Prime from hp')
      (show a.Prime from ha') (by omega : k ≠ 0) (by omega : b ≠ 0) h
    rfl
  have hsub : T.image f ⊆ (gridSupport q y).filter (fun i => ¬ i.Prime) := by
    intro i hi'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨hp,hk,hle,he⟩ := hs _ hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pow_pos hp.pos, hle⟩, he⟩, Nat.Prime.not_prime_pow hk⟩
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
    _ = ∑ i ∈ T.image f, gridWeight y i := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hp,hk,hle,_⟩ := hs _ hx
      have hyx : (f x : ℝ) ≤ y := (Nat.le_floor_iff hy).mp hle
      unfold f at hyx
      rw [Nat.cast_pow] at hyx
      unfold gridWeight f w
      rw [ArithmeticFunction.vonMangoldt_apply_pow
        (by omega : x.2 ≠ 0), ArithmeticFunction.vonMangoldt_apply_prime hp,
        Nat.cast_pow, max_eq_left (sub_nonneg.mpr hyx)]
    _ = _ := by
      refine Finset.sum_subset hsub fun n hn hx => ?_
      unfold gridWeight
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr ?_, mul_zero]
      intro hpp
      obtain ⟨p,hp,k,hk,hprime,hk0,rfl⟩ := (isPrimePow_nat_iff_bounded n).mp hpp
      simp only [Finset.mem_filter, gridSupport, Finset.mem_Icc] at hn
      have hk2 : 2 ≤ k := by
        by_contra! h
        rw [show k = 1 by omega, pow_one] at hn
        exact hn.2 hprime
      apply hx
      refine Finset.mem_image.mpr ⟨⟨p,k⟩,?_,rfl⟩
      simp only [T, S, f, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hprime.two_le, hp.trans hn.1.1.2⟩, hprime⟩,
        ⟨⟨hk2, hk.trans hn.1.1.2⟩, hn.1.2⟩⟩,hn.1.1.2⟩

theorem level_projection (q t : ℕ) (hq : 2 ≤ q) :
    let y := (q : ℝ) * t + 1
    levelTotal q y = q.totient * (gridR q t + powerTail q y) := by
  intro y
  letI : NeZero q := ⟨by omega⟩
  have ep : gridR q t = ∑ n ∈ (gridSupport q y).filter Nat.Prime, gridWeight y n :=
    grid_primes q t hq
  rw [level_orthogonality, ep, grid_powers q (show 0 ≤ y by unfold y; positivity),
    Finset.sum_filter_add_sum_filter_not]

/-- The shift has a single pair of Laurent coefficients k,b per modulus,
independent of the height. -/
structure PerronEstimates : Prop where
  shift : ∀ (q : ℕ) [NeZero q], 2 ≤ q →
    ∃ k b : ℝ, |k| ≤ (q.totient : ℝ) ∧ |b| ≤ q.totient * (6 + 3 * log q) ∧
      ∀ y : ℝ, 8 ≤ y →
        |primitiveTotal q y - y ^ 2 / 2 + (∑' z : StripZero q, zeroTerm y z) -
          y * (k * (log y - 1) + b)| ≤ q.totient * (√y * (26 + log q))

private theorem residue_bound {q : ℕ} {y k b : ℝ} (hy : 8 ≤ y)
    (hk : |k| ≤ (q.totient : ℝ)) (hb : |b| ≤ q.totient * (6 + 3 * log q)) :
    |y * (k * (log y - 1) + b)| ≤ q.totient * (y * (7 + 3 * log q + log y)) := by
  have y0 : 0 ≤ y := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ y)
  have he : |log y - 1| ≤ log y + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := mul_le_mul hk he (abs_nonneg _) (Nat.cast_nonneg _)
  rw [abs_mul, abs_of_nonneg y0]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) y0).trans ?_
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hh y0, mul_le_mul_of_nonneg_left hb y0]

private theorem mass_error (q : ℕ) {y : ℝ} (hy : 0 < y) :
    mass y * explicitError q y =
      y * (7 + 3 * log q + log y) + y * (log q / log 2) * log y + √y * (26 + log q) := by
  have hs : 0 < √y := by positivity
  unfold mass explicitError
  rw [mul_add, mul_assoc y (√y), mul_div_cancel₀ _ hs.ne',
    mul_comm y (√y), mul_assoc (√y) y, mul_div_cancel₀ _ hy.ne']
  ring

private theorem combine_grid {q : ℕ} {y R L P Z T : ℝ} (hy : 0 < y)
    (hφ : (0 : ℝ) < q.totient)
    (hproj : L = q.totient * R)
    (hz : |Z| ≤ q.totient * (mass y * zeroCost q))
    (hr : |T| ≤ q.totient * (y * (7 + 3 * log q + log y)))
    (hv : |P - y ^ 2 / 2 + Z - T| ≤ q.totient * (√y * (26 + log q)))
    (he : |L - P| ≤ q.totient * (y * (log q / log 2) * log y)) :
    |R - y ^ 2 / (2 * q.totient : ℝ)| ≤ mass y * (zeroCost q + explicitError q y) := by
  have hdiv : (q.totient : ℝ) * (y ^ 2 / (2 * q.totient : ℝ)) = y ^ 2 / 2 := by
    rw [← div_div, mul_div_cancel₀ _ hφ.ne']
  rw [mul_add, mass_error q hy, abs_le]
  rw [abs_le] at hz hr hv he
  constructor <;> apply le_of_mul_le_mul_left _ hφ <;>
    linarith only [hproj, hdiv, hz.1, hz.2, hr.1, hr.2, hv.1, hv.2, he.1, he.2]

theorem gridFormula_of_dirichlet (hh : HadamardIdentity) (hc : CharacterEstimates)
    (hp : PerronEstimates) (hg : OpenStrip) : GridFormula := by
  intro q t hq y hy
  letI : NeZero q := ⟨by omega⟩
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have y0 : 0 < y := by linarith
  obtain ⟨k, b, hk, hb, hv⟩ := hp.shift q hq
  exact combine_grid y0 hφ (level_projection q t hq)
    (zeroSum_bound hh hc hg hq y0) (residue_bound hy hk hb)
    (hv y hy) (imprimitive_bound q hq hy)

end
end M149

-- Adapted from GammaLower.lean

/-! A lower bound for log π − Γ′(1) from sixteen harmonic terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace M149

open Real Filter

private noncomputable def correctedHarmonic (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - log n - (n : ℝ)⁻¹ / 2

/-- Apply log t ≤ sinh (log t) at t = (x+1)/x. -/
private theorem log_increment (x : ℝ) (hx : 0 < x) :
    log (x+1) - log x ≤ (x⁻¹ + (x+1)⁻¹) / 2 := by
  have ht : 1 ≤ (x+1) / x := (one_le_div hx).mpr (by linarith)
  have he := Real.self_le_sinh_iff.mpr (Real.log_nonneg ht)
  rw [Real.sinh_log (by positivity), Real.log_div (by positivity) hx.ne'] at he
  refine he.trans_eq ?_
  rw [inv_div]
  field_simp
  <;> ring

private theorem corrected_step (n : ℕ) (hn : 0 < n) :
    correctedHarmonic n ≤ correctedHarmonic (n+1) := by
  unfold correctedHarmonic
  rw [harmonic_succ]
  push_cast
  linarith only [log_increment (n : ℝ) (by positivity)]

/-- The corrected expression increases toward Euler's constant.
It suffices to compare it to the uncorrected sequence before taking the limit. -/
private theorem euler_lower : 0.5768 ≤ Real.eulerMascheroniConstant := by
  have base : 0.5768 ≤ correctedHarmonic 16 := by
    have hh : (harmonic 16 : ℝ) = 2436559 / 720720 := by norm_num
    have hl : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    unfold correctedHarmonic
    rw [hh, Nat.cast_ofNat, hl]
    norm_num
    linarith only [Real.log_two_lt_d9]
  refine base.trans ?_
  apply ge_of_tendsto Real.tendsto_harmonic_sub_log
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
  have h : correctedHarmonic 16 ≤ correctedHarmonic n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (corrected_step k (by omega))
  refine h.trans ?_
  unfold correctedHarmonic
  exact sub_le_self _ (by positivity)

/-- The tangent estimate for log at (25/8)/π avoids estimating exp. -/
private theorem log_pi_lower : 1.1445 ≤ log π := by
  have ht : ((5 : ℝ)^2 / 2^3) / π ≤ 0.9948 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith only [Real.pi_gt_d4]
  have he := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < ((5 : ℝ)^2 / 2^3) / π by positivity)
  have hl := he.trans (sub_le_sub ht (le_refl (1 : ℝ)))
  rw [Real.log_div (by positivity) Real.pi_pos.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith only [hl, Real.log_two_lt_d9, Real.log_five_gt_d9]

theorem gammaLower : 1.721 ≤ gammaConstant := by
  rw [gammaConstant, sub_eq_add_neg, ← Real.eulerMascheroniConstant_eq_neg_deriv]
  linarith only [euler_lower, log_pi_lower]

end M149

-- Adapted from ZetaSlope.lean

/-! The primitive logarithmic derivative at level two.
Ten terms of the nonnegative von Mangoldt series already exceed one half. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace M149
noncomputable section

open Finset DirichletCharacter
open scoped ArithmeticFunction.vonMangoldt

private theorem zetaOfConductorOne {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hd : d = 1) : LFunction χ = riemannZeta := by
  subst d
  exact LFunction_modOne_eq

private theorem primitiveSlope_two :
    primitiveSlope 2 = (deriv riemannZeta 2 / riemannZeta 2).re := by
  classical
  have hc : Fintype.card (DirichletCharacter ℂ 2) = 1 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_two]
  let χ := (1 : DirichletCharacter ℂ 2)
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hz : LFunction χ.primitiveCharacter = riemannZeta :=
    zetaOfConductorOne χ.primitiveCharacter DirichletCharacter.conductor_one
  unfold primitiveSlope
  rw [univ_eq_singleton_of_card_one χ hc, Finset.sum_singleton]
  change (deriv (LFunction χ.primitiveCharacter) 2 / LFunction χ.primitiveCharacter 2).re = _
  rw [hz]

private theorem zetaSlopeSeries :
    HasSum (fun n : ℕ => Λ n / (n : ℝ)^2) (-(deriv riemannZeta 2 / riemannZeta 2).re) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).LSeriesHasSum
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div] at h
  unfold LSeriesHasSum at h
  simpa only [LSeries.term_of_ne_zero' (show (2 : ℂ) ≠ 0 by norm_num), Complex.cpow_two,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
    Complex.neg_re] using Complex.hasSum_re h

private theorem fifthPowerLogBound (p a : ℕ) (h : (2 : ℝ)^a ≤ (p : ℝ)^5) :
    (a : ℝ) * Real.log 2 ≤ 5 * Real.log p := by
  have u := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at u
  norm_num at u
  exact u

private theorem tenTerms :
    (0.5 : ℝ) ≤ ∑ n ∈ ({2,3,4,5,7,8,9,11,13,16} : Finset ℕ), Λ n / (n : ℝ)^2 := by
  have v4 : Λ 4 = Λ 2 := ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 2) (by decide)
  have v8 : Λ 8 = Λ 2 := ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 3) (by decide)
  have v9 : Λ 9 = Λ 3 := ArithmeticFunction.vonMangoldt_apply_pow (n := 3) (k := 2) (by decide)
  have v16 : Λ 16 = Λ 2 := ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 4) (by decide)
  have l5 := fifthPowerLogBound 5 11 (by norm_num)
  have l7 := fifthPowerLogBound 7 14 (by norm_num)
  have l11 := fifthPowerLogBound 11 17 (by norm_num)
  have l13 := fifthPowerLogBound 13 18 (by norm_num)
  norm_num at l5 l7 l11 l13
  norm_num [Finset.sum_insert, v4, v8, v9, v16,
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 2 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 3 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 5 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 7 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 11 by decide),
    ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 13 by decide)]
  linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9, l5, l7, l11, l13]

/-- At modulus two, the unique primitive L-function is the Riemann zeta function. -/
theorem zetaSlope : primitiveSlope 2 ≤ -0.5 := by
  rw [primitiveSlope_two]
  have h : (0.5 : ℝ) ≤ -(deriv riemannZeta 2 / riemannZeta 2).re :=
    tenTerms.trans (sum_le_hasSum _ (fun n _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) zetaSlopeSeries)
  linarith only [h]


end
end M149

-- Adapted from EulerSlope.lean

/-!
The averaged primitive logarithmic derivative at 2 has nonpositive sign.
Compatibility of primitive evaluation with multiplication on the subgroup
of coprime conductors gives sign term by term, including at the bad primes.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace M149
noncomputable section
open Real Finset DirichletCharacter
variable {q : ℕ} [NeZero q]

/-- Primitive values vanish off the subgroup of characters whose conductors
are coprime to n. On that subgroup, multiplication is compatible with
primitive evaluation, by passing to the lcm of the conductors. -/
def primitiveValue (n : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  χ.primitiveCharacter (n : ZMod χ.conductor)

private theorem primitiveValue_ne (n : ℕ) (χ : DirichletCharacter ℂ q) :
    primitiveValue n χ ≠ 0 ↔ n.Coprime χ.conductor := by
  unfold primitiveValue
  rw [MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime]

private theorem primitiveValue_mul (n : ℕ) (χ ψ : DirichletCharacter ℂ q)
    (hχ : n.Coprime χ.conductor) :
    primitiveValue n (χ * ψ) = primitiveValue n χ * primitiveValue n ψ := by
  by_cases hψ : n.Coprime ψ.conductor
  · have hd := Nat.lcm_dvd χ.conductor_dvd_level ψ.conductor_dvd_level
    have hc : n.Coprime (χ.conductor.lcm ψ.conductor) := by
      exact (hχ.mul_right hψ).coprime_div_right (Nat.gcd_dvd_mul _ _)
    have h := primitiveCharacter_changeLevel_apply hd
      (χ.primitiveCharacter.mul ψ.primitiveCharacter) (n : ℤ)
    rw [DirichletCharacter.mul, MonoidHom.map_mul, ← changeLevel_trans, ← changeLevel_trans,
      changeLevel_primitiveCharacter, changeLevel_primitiveCharacter,
      primitiveCharacter_apply_of_isCoprime _ hc.isCoprime, MulChar.mul_apply,
      changeLevel_eq_cast_of_dvd' _ _ hc.isCoprime,
      changeLevel_eq_cast_of_dvd' _ _ hc.isCoprime] at h
    simpa only [primitiveValue,Int.cast_natCast] using h
  · have he : ¬ n.Coprime (χ * ψ).conductor := by
      intro hh
      have hi : n.Coprime χ⁻¹.conductor := by rwa [conductor_inv]
      have h' : n.Coprime (χ⁻¹ * (χ * ψ)).conductor :=
        Nat.Coprime.of_dvd_right (conductor_mul_dvd_lcm_conductor _ _)
          ((hi.mul_right hh).coprime_div_right (Nat.gcd_dvd_mul _ _))
      exact hψ (by simpa only [inv_mul_cancel_left] using h')
    rw [not_ne_iff.mp (mt (primitiveValue_ne _ _).mp he),
      not_ne_iff.mp (mt (primitiveValue_ne _ _).mp hψ), mul_zero]

theorem primitiveValue_sum_nonneg (q : ℕ) [NeZero q] (n : ℕ) :
    0 ≤ ∑ χ : DirichletCharacter ℂ q, (primitiveValue n χ).re := by
  by_cases h : ∃ χ : DirichletCharacter ℂ q, primitiveValue n χ ≠ 0 ∧ primitiveValue n χ ≠ 1
  · obtain ⟨χ,hχ,he⟩ := h
    have hs : ∑ ψ : DirichletCharacter ℂ q, primitiveValue n ψ = 0 := by
      refine eq_zero_of_mul_eq_self_left he ?_
      rw [Finset.mul_sum]
      exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun ψ =>
        (primitiveValue_mul n χ ψ ((primitiveValue_ne _ _).mp hχ)).symm
    rw [← Complex.re_sum, hs, Complex.zero_re]
  · refine Finset.sum_nonneg fun χ _ => ?_
    by_cases hχ : primitiveValue n χ = 0
    · simp [hχ]
    · have he : primitiveValue n χ = 1 := by
        by_contra hn
        exact h ⟨χ,hχ,hn⟩
      simp [he]

theorem slope_expansion (χ : DirichletCharacter ℂ q) :
    HasSum (fun n : ℕ => (χ (n : ZMod q)).re * ArithmeticFunction.vonMangoldt n / (n : ℝ)^2)
      (-(deriv (LFunction χ) 2 / LFunction χ 2).re) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := LSeriesSummable_twist_vonMangoldt χ hs
  unfold LSeriesSummable at h
  rw [deriv_LFunction_eq_deriv_LSeries _ hs, LFunction_eq_LSeries _ hs, ← Complex.neg_re,
    ← neg_div, ← LSeries_twist_vonMangoldt_eq _ hs]
  refine (Complex.hasSum_re h.hasSum).congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_two]
  change _ = (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^2).re
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem primitiveSlope_nonpos (q : ℕ) [NeZero q] : primitiveSlope q ≤ 0 := by
  let f := fun (χ : DirichletCharacter ℂ q) (n : ℕ) =>
    (primitiveValue n χ).re * ArithmeticFunction.vonMangoldt n / (n : ℝ)^2
  have h : HasSum (fun n : ℕ => ∑ χ : DirichletCharacter ℂ q, f χ n) (-primitiveSlope q) := by
    unfold primitiveSlope
    rw [← Finset.sum_neg_distrib]
    refine hasSum_sum (f := f) fun χ _ => ?_
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact slope_expansion χ.primitiveCharacter
  apply neg_nonneg.mp
  rw [← h.tsum_eq]
  refine tsum_nonneg fun n => ?_
  unfold f
  rw [← Finset.sum_div, ← Finset.sum_mul]
  exact div_nonneg (mul_nonneg (primitiveValue_sum_nonneg q n)
    ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)

theorem eulerSlope (q : ℕ) [NeZero q] (hq : 3 ≤ q) : primitiveSlope q ≤ 0 :=
  primitiveSlope_nonpos q

end
end M149

namespace M149
theorem characterEstimates : CharacterEstimates :=
  ⟨gammaLower, zetaSlope, eulerSlope⟩
theorem sufficient (hh : HadamardIdentity) (hp : OpenStrip → PerronEstimates)
    (h : OpenStrip) : GridFormula :=
  gridFormula_of_dirichlet hh characterEstimates (hp h) h
#print axioms characterEstimates
#print axioms sufficient
end M149
