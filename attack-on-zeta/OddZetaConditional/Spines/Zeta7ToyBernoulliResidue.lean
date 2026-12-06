import Mathlib
import OddZetaConditional.Spines.Zeta7ThirteenHankel

/-!
# Actual Bernoulli moment residues for the fixed-q = 13 toy

This module uses Mathlib's proved von Staudt--Clausen theorem. For every
positive even index it proves that `13 * B_(2k)` has denominator prime to
13 and residue `-1` precisely when `12` divides `2k`.

The moment is the actual rational number

  `(-1)^e * B_(2e+2) * (2e+3)*(2e+4)*(2e+5)*(2e+6)*(2e+7) / 720`.

Consequently its 13-multiple is integral at 13 for every natural degree.
For degrees `65, ..., 89` its residues are exactly the sequence used in
`Zeta7ThirteenHankel`: 10, 1, and 11 at offsets 0, 6, and 12, and zero
elsewhere. No Bernoulli value is supplied as a hypothesis or evaluated
by an external oracle.

Polynomial quotient transport and rational pole residues are separate
edges. Prepared source is distinct from a native work pass.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7ToyBernoulliResidue

open scoped BigOperators

private theorem prime_thirteen : Nat.Prime 13 := by norm_num
private instance thirteenPrime : Fact (Nat.Prime 13) := ⟨prime_thirteen⟩

/-- A rational number whose reduced denominator is prime to 13. -/
def IntegralAt13 (q : ℚ) : Prop := ¬ 13 ∣ q.den

/-- Ordinary rational reduction is used only after its denominator is a unit. -/
def HasResidue13 (q : ℚ) (r : ZMod 13) : Prop :=
  IntegralAt13 q ∧ (q : ZMod 13) = r

theorem integralAt13_den_cast_ne_zero {q : ℚ} (hq : IntegralAt13 q) :
    (q.den : ZMod 13) ≠ 0 := by
  intro hz
  exact hq ((ZMod.natCast_eq_zero_iff q.den 13).mp hz)

theorem integralAt13_add {q r : ℚ} (hq : IntegralAt13 q) (hr : IntegralAt13 r) :
    IntegralAt13 (q + r) := by
  intro h
  rcases prime_thirteen.dvd_mul.mp (h.trans (Rat.add_den_dvd q r)) with hq' | hr'
  · exact hq hq'
  · exact hr hr'

theorem integralAt13_sub {q r : ℚ} (hq : IntegralAt13 q) (hr : IntegralAt13 r) :
    IntegralAt13 (q - r) := by
  intro h
  rcases prime_thirteen.dvd_mul.mp (h.trans (Rat.sub_den_dvd q r)) with hq' | hr'
  · exact hq hq'
  · exact hr hr'

theorem integralAt13_mul {q r : ℚ} (hq : IntegralAt13 q) (hr : IntegralAt13 r) :
    IntegralAt13 (q * r) := by
  intro h
  rcases prime_thirteen.dvd_mul.mp (h.trans (Rat.mul_den_dvd q r)) with hq' | hr'
  · exact hq hq'
  · exact hr hr'

theorem hasResidue13_intCast (z : ℤ) : HasResidue13 (z : ℚ) (z : ZMod 13) := by
  constructor
  · norm_num [IntegralAt13]
  · exact Rat.cast_intCast z

theorem hasResidue13_add {q r : ℚ} {a b : ZMod 13}
    (hq : HasResidue13 q a) (hr : HasResidue13 r b) :
    HasResidue13 (q + r) (a + b) := by
  refine ⟨integralAt13_add hq.1 hr.1, ?_⟩
  rw [Rat.cast_add_of_ne_zero (integralAt13_den_cast_ne_zero hq.1)
    (integralAt13_den_cast_ne_zero hr.1), hq.2, hr.2]

theorem hasResidue13_sub {q r : ℚ} {a b : ZMod 13}
    (hq : HasResidue13 q a) (hr : HasResidue13 r b) :
    HasResidue13 (q - r) (a - b) := by
  refine ⟨integralAt13_sub hq.1 hr.1, ?_⟩
  rw [Rat.cast_sub_of_ne_zero (integralAt13_den_cast_ne_zero hq.1)
    (integralAt13_den_cast_ne_zero hr.1), hq.2, hr.2]

theorem hasResidue13_mul {q r : ℚ} {a b : ZMod 13}
    (hq : HasResidue13 q a) (hr : HasResidue13 r b) :
    HasResidue13 (q * r) (a * b) := by
  refine ⟨integralAt13_mul hq.1 hr.1, ?_⟩
  rw [Rat.cast_mul_of_ne_zero (integralAt13_den_cast_ne_zero hq.1)
    (integralAt13_den_cast_ne_zero hr.1), hq.2, hr.2]

theorem hasResidue13_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (a : ι → ZMod 13) (hf : ∀ i ∈ s, HasResidue13 (f i) (a i)) :
    HasResidue13 (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf
      simpa using hasResidue13_intCast 0
  | @insert i s hi ih =>
      intro hf
      simp only [Finset.sum_insert hi]
      exact hasResidue13_add (hf i (by simp))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Reduction of an explicitly written fraction with a denominator prime to 13. -/
theorem hasResidue13_int_div_nat (a : ℤ) (d : ℕ) (hd : ¬ 13 ∣ d) :
    HasResidue13 ((a : ℚ) / d) ((a : ZMod 13) / (d : ZMod 13)) := by
  have hdenZ : ((((a : ℚ) / d).den : ℕ) : ℤ) ∣ (d : ℤ) := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a (d : ℤ)
  have hden : ((a : ℚ) / d).den ∣ d := Int.natCast_dvd_natCast.mp hdenZ
  have hdmod : (d : ZMod 13) ≠ 0 := by
    intro hz
    exact hd ((ZMod.natCast_eq_zero_iff d 13).mp hz)
  constructor
  · intro h
    exact hd (h.trans hden)
  · simpa only [Rat.cast_intCast, Rat.cast_natCast] using
      (Rat.cast_div_of_ne_zero (α := ZMod 13) (p := (a : ℚ)) (q := (d : ℚ))
        (by simp) (by simpa using hdmod))

/-- A residue statement provides an exact denominator-cleared integer certificate. -/
theorem HasResidue13.denominator_certificate {q : ℚ} {r : ZMod 13}
    (h : HasResidue13 q r) :
    ∃ d : ℕ, ¬ 13 ∣ d ∧ ∃ a : ℤ,
      q = (a : ℚ) / d ∧ (a : ZMod 13) = (d : ZMod 13) * r := by
  refine ⟨q.den, h.1, q.num, (Rat.num_div_den q).symm, ?_⟩
  have hc : (q.num : ZMod 13) / (q.den : ZMod 13) = r := by
    simpa only [Rat.cast_def] using h.2
  have hm := (div_eq_iff (integralAt13_den_cast_ne_zero h.1)).mp hc
  simpa only [mul_comm] using hm

private def correctionPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k

private lemma thirteen_mem_correctionPrimes_iff {k : ℕ} (hk : 0 < k) :
    13 ∈ correctionPrimes k ↔ 12 ∣ 2 * k := by
  constructor
  · intro h
    have hd := (Finset.mem_filter.mp h).2.2
    simpa using hd
  · intro hd
    have hle : 12 ≤ 2 * k := Nat.le_of_dvd (by omega) hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), prime_thirteen, ?_⟩
    simpa using hd

private lemma hasResidue13_thirteen_div_prime {p : ℕ} (hp : p.Prime) :
    HasResidue13 ((13 : ℚ) / p) (if p = 13 then 1 else 0) := by
  by_cases heq : p = 13
  · subst p
    norm_num [HasResidue13, IntegralAt13]
  · have hcop : Nat.Coprime 13 p :=
      (Nat.coprime_primes prime_thirteen hp).mpr (Ne.symm heq)
    have hd : ¬ 13 ∣ p := (Nat.Prime.coprime_iff_not_dvd prime_thirteen).mp hcop
    have hr := hasResidue13_int_div_nat 13 p hd
    have h13 : (13 : ZMod 13) = 0 := by decide
    simpa [heq, h13] using hr

/-- The actual Bernoulli residue follows from the proved integer correction sum. -/
theorem hasResidue13_scaled_bernoulli (k : ℕ) (hk : 0 < k) :
    HasResidue13 ((13 : ℚ) * bernoulli (2 * k))
      (-(if 12 ∣ 2 * k then (1 : ZMod 13) else 0)) := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  have hz' : bernoulli (2 * k) +
      (∑ p ∈ correctionPrimes k, (1 : ℚ) / p) = (z : ℚ) := by
    simpa only [correctionPrimes] using hz.symm
  have hs : (∑ p ∈ correctionPrimes k, (13 : ℚ) / p) =
      13 * ∑ p ∈ correctionPrimes k, (1 : ℚ) / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hdecomp : (13 : ℚ) * bernoulli (2 * k) =
      ((13 * z : ℤ) : ℚ) - ∑ p ∈ correctionPrimes k, (13 : ℚ) / p := by
    rw [hs]
    push_cast
    linarith [hz']
  have hsum : HasResidue13
      (∑ p ∈ correctionPrimes k, (13 : ℚ) / p)
      (∑ p ∈ correctionPrimes k, if p = 13 then (1 : ZMod 13) else 0) :=
    hasResidue13_sum (correctionPrimes k) _ _ fun p hp =>
      hasResidue13_thirteen_div_prime (Finset.mem_filter.mp hp).2.1
  have hsumval : (∑ p ∈ correctionPrimes k, if p = 13 then (1 : ZMod 13) else 0) =
      if 12 ∣ 2 * k then 1 else 0 := by
    simp [thirteen_mem_correctionPrimes_iff hk]
  have hzmod : ((13 * z : ℤ) : ZMod 13) = 0 := by
    rw [Int.cast_mul]
    change (13 : ZMod 13) * (z : ZMod 13) = 0
    rw [show (13 : ZMod 13) = 0 by decide, zero_mul]
  have hr := hasResidue13_sub (hasResidue13_intCast (13 * z)) hsum
  rw [← hdecomp] at hr
  simpa only [hzmod, hsumval, zero_sub] using hr

/-- The integer five-factor coefficient in the actual seventh-zeta moment. -/
def momentNumerator (e : ℕ) : ℤ :=
  (-1 : ℤ) ^ e * (2 * e + 3 : ℕ) * (2 * e + 4 : ℕ) *
    (2 * e + 5 : ℕ) * (2 * e + 6 : ℕ) * (2 * e + 7 : ℕ)

/-- The rational monomial moment, with Mathlib's actual Bernoulli number. -/
def monomialMoment (e : ℕ) : ℚ :=
  (momentNumerator e : ℚ) * bernoulli (2 * e + 2) / 720

theorem hasResidue13_scaled_monomialMoment (e : ℕ) :
    HasResidue13 ((13 : ℚ) * monomialMoment e)
      ((momentNumerator e : ZMod 13) / (720 : ZMod 13) *
        (-(if 12 ∣ 2 * e + 2 then (1 : ZMod 13) else 0))) := by
  have hb := hasResidue13_scaled_bernoulli (e + 1) (by omega)
  have hc := hasResidue13_int_div_nat (momentNumerator e) 720 (by decide)
  have hr := hasResidue13_mul hc hb
  have hindex : 2 * (e + 1) = 2 * e + 2 := by omega
  rw [hindex] at hr
  have heq : ((momentNumerator e : ℚ) / 720) *
      ((13 : ℚ) * bernoulli (2 * e + 2)) = (13 : ℚ) * monomialMoment e := by
    unfold monomialMoment
    ring
  simp only [Nat.cast_ofNat] at hr
  rw [heq] at hr
  exact hr

/-- This all-degree estimate is available for polynomial quotient transport. -/
theorem scaled_monomialMoment_integral (e : ℕ) :
    IntegralAt13 ((13 : ℚ) * monomialMoment e) :=
  (hasResidue13_scaled_monomialMoment e).1

private theorem finite_moment_residue (n : Fin 25) :
    (momentNumerator (65 + n.val) : ZMod 13) / (720 : ZMod 13) *
        (-(if 12 ∣ 2 * (65 + n.val) + 2 then (1 : ZMod 13) else 0)) =
      (Zeta7ThirteenHankel.reducedMoment n.val : ZMod 13) := by
  have h720 : (720 : ZMod 13) ≠ 0 := by decide
  have hinv : (720 : ZMod 13)⁻¹ = 8 := by
    apply mul_left_cancel₀ h720
    rw [mul_inv_cancel₀ h720] <;> decide
  simp only [div_eq_mul_inv, hinv]
  fin_cases n <;> decide

/-- The 25 actual scaled moments have exactly the finite Hankel residue sequence. -/
theorem scaled_monomialMoment_residue (n : Fin 25) :
    HasResidue13 ((13 : ℚ) * monomialMoment (65 + n.val))
      (Zeta7ThirteenHankel.reducedMoment n.val : ZMod 13) := by
  have h := hasResidue13_scaled_monomialMoment (65 + n.val)
  rw [finite_moment_residue n] at h
  exact h

/-- A denominator-cleared version of the finite actual-moment edge. -/
theorem scaled_monomialMoment_denominator_certificate (n : Fin 25) :
    ∃ d : ℕ, ¬ 13 ∣ d ∧ ∃ a : ℤ,
      (13 : ℚ) * monomialMoment (65 + n.val) = (a : ℚ) / d ∧
      (a : ZMod 13) = (d : ZMod 13) * Zeta7ThirteenHankel.reducedMoment n.val :=
  (scaled_monomialMoment_residue n).denominator_certificate

end AttackOnZeta.Zeta7ToyBernoulliResidue
