import KTheta6N.Spine.KTFamily
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/- Changed imports for the fixed 6n package on native Lean 4.33.0. -/

/-!
An explicit finite-prime integrality multiplier for the actual KTheta family.

The elementary finite-product valuation argument and the denominator-prime
argument below adapt Apery/Norm.lean and Apery/Arith/DirectBound.lean from
mo271/Zeta5, commit 7fe736760f4b96bfdb4334b68e3b3124ecbe10b0,
Apache-2.0.  No Apery arithmetic module is imported; all declarations here
refer to the KTheta family or a generic rational polynomial.

The equivalence includes every prime outside the chosen finite set.  A
normalizer supported only on that set cannot repair a denominator elsewhere.
The final common-denominator specialization is unconditional but comes with
no useful asymptotic growth claim.  This is source prepared without Lean
execution; native compilation and axiom auditing remain required.
-/

namespace KTheta.Normalization

open Polynomial Finset
open scoped BigOperators

noncomputable section

/-- The supported prime-product multiplier. Nonprime entries in s do not
contribute; exponents may have either sign. -/
def normalizer (s : Finset ℕ) (L : ℕ → ℤ) : ℚ :=
  ∏ p ∈ s.filter Nat.Prime, (p : ℚ) ^ (-L p)

theorem normalizer_pos (s : Finset ℕ) (L : ℕ → ℤ) :
    0 < normalizer s L := by
  unfold normalizer
  apply Finset.prod_pos
  intro p hp
  exact zpow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _

private theorem valuation_prod (p : ℕ) [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haz := hf a (Finset.mem_insert_self a s)
    have hsz : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul haz (Finset.prod_ne_zero_iff.mpr hsz), ih hsz]

/-- Exact valuation at every prime, both inside and outside s. -/
theorem normalizer_valuation (s : Finset ℕ) (L : ℕ → ℤ)
    (p : ℕ) [hp : Fact p.Prime] :
    padicValRat p (normalizer s L) = if p ∈ s then -L p else 0 := by
  classical
  unfold normalizer
  rw [valuation_prod p _ _ (fun q hq =>
    zpow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hq).2.ne_zero))]
  simp only [padicValRat.zpow, padicValRat.of_nat]
  have hval : ∀ q ∈ s.filter Nat.Prime,
      (padicValNat p q : ℤ) = if q = p then 1 else 0 := by
    intro q hq
    letI : Fact q.Prime := ⟨(Finset.mem_filter.mp hq).2⟩
    by_cases hqp : q = p
    · subst q
      simp [padicValNat.self hp.out.one_lt]
    · simp only [padicValNat_primes (Ne.symm hqp), if_neg hqp, Nat.cast_zero]
  rw [Finset.sum_congr rfl (fun q hq => by rw [hval q hq])]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, hp.out, and_true]

/-- The exact logarithmic accounting identity. -/
theorem log_normalizer (s : Finset ℕ) (L : ℕ → ℤ) :
    Real.log (normalizer s L : ℝ) =
      -(∑ p ∈ s.filter Nat.Prime, (L p : ℝ) * Real.log (p : ℝ)) := by
  unfold normalizer
  push_cast
  rw [Real.log_prod (fun p hp =>
    zpow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero))]
  simp only [Real.log_zpow, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- A rational is an integer exactly when all prime valuations are
nonnegative. The convention at zero causes no exception here. -/
theorem rational_integer_iff (q : ℚ) :
    (∃ z : ℤ, q = (z : ℚ)) ↔ ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q := by
  constructor
  · rintro ⟨z, rfl⟩ p hp
    letI : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.of_int]
    exact Int.natCast_nonneg _
  · intro h
    by_contra hne
    have hden : q.den ≠ 1 := fun h1 =>
      hne ⟨q.num, (Rat.coe_int_num_of_den_eq_one h1).symm⟩
    let p := q.den.minFac
    have hpp : p.Prime := Nat.minFac_prime hden
    letI : Fact p.Prime := ⟨hpp⟩
    have hdvd : p ∣ q.den := Nat.minFac_dvd _
    have hnum : ¬ (p : ℤ) ∣ q.num := by
      intro hd
      have hdg : p ∣ Nat.gcd q.num.natAbs q.den :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hd) hdvd
      rw [q.reduced] at hdg
      exact hpp.ne_one (Nat.dvd_one.mp hdg)
    have h1 : padicValInt p q.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
    have h2 : 1 ≤ padicValNat p q.den :=
      one_le_padicValNat_of_dvd q.den_ne_zero hdvd
    have h0 := h p hpp
    rw [padicValRat_def, h1] at h0
    omega

/-- Integral coefficients are equivalent to an actual polynomial lift. -/
theorem integer_lift_iff (f : Polynomial ℚ) :
    (∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = f) ↔
      ∀ p : ℕ, p.Prime → ∀ i, 0 ≤ padicValRat p (f.coeff i) := by
  constructor
  · rintro ⟨Q, rfl⟩ p hp i
    simp only [Polynomial.coeff_map]
    exact (rational_integer_iff _).mp ⟨Q.coeff i, rfl⟩ p hp
  · intro h
    have hlift : f ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      obtain ⟨z, hz⟩ := (rational_integer_iff (f.coeff i)).mpr (fun p hp => h p hp i)
      exact ⟨z, by simp [hz]⟩
    obtain ⟨Q, hQ⟩ := hlift
    exact ⟨Q, hQ⟩

/-- The complete local condition for the chosen multiplier: requested
depth L p at supported primes, and integrality at every other prime. -/
def LocalBounds (f : Polynomial ℚ) (s : Finset ℕ) (L : ℕ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i, f.coeff i = 0 ∨
    (if p ∈ s then L p else 0) ≤ padicValRat p (f.coeff i)

/-- Necessary and sufficient local conditions for the explicit multiplier.
No nonzero-polynomial or denominator-support hypothesis is omitted. -/
theorem integral_normalizer_iff (f : Polynomial ℚ) (s : Finset ℕ)
    (L : ℕ → ℤ) :
    (∃ Q : Polynomial ℤ,
      Q.map (Int.castRingHom ℚ) = C (normalizer s L) * f) ↔
      LocalBounds f s L := by
  rw [integer_lift_iff]
  have hm : normalizer s L ≠ 0 := (normalizer_pos s L).ne'
  constructor
  · intro h p hp i
    letI : Fact p.Prime := ⟨hp⟩
    by_cases hi : f.coeff i = 0
    · exact Or.inl hi
    · right
      have hv := h p hp i
      rw [Polynomial.coeff_C_mul, padicValRat.mul hm hi,
        normalizer_valuation] at hv
      by_cases hs : p ∈ s <;> simp only [hs, if_true, if_false] at hv ⊢ <;> omega
  · intro h p hp i
    letI : Fact p.Prime := ⟨hp⟩
    by_cases hi : f.coeff i = 0
    · simp only [Polynomial.coeff_C_mul, hi, mul_zero, padicValRat.zero, le_refl]
    · have hv := (h p hp i).resolve_left hi
      rw [Polynomial.coeff_C_mul, padicValRat.mul hm hi, normalizer_valuation]
      by_cases hs : p ∈ s <;> simp only [hs, if_true, if_false] at hv ⊢ <;> omega

/-- Convenient sufficient form with separate inside and outside obligations. -/
theorem integral_normalizer_of_bounds (f : Polynomial ℚ) (s : Finset ℕ)
    (L : ℕ → ℤ)
    (hin : ∀ p ∈ s, p.Prime → ∀ i,
      f.coeff i = 0 ∨ L p ≤ padicValRat p (f.coeff i))
    (hout : ∀ p : ℕ, p.Prime → p ∉ s → ∀ i,
      f.coeff i = 0 ∨ 0 ≤ padicValRat p (f.coeff i)) :
    ∃ Q : Polynomial ℤ,
      Q.map (Int.castRingHom ℚ) = C (normalizer s L) * f := by
  apply (integral_normalizer_iff f s L).mpr
  intro p hp i
  by_cases hs : p ∈ s
  · simpa only [if_pos hs] using hin p hs hp i
  · simpa only [if_neg hs] using hout p hp hs i

/-- The fully explicit family multiplier for any selected finite prime
sets and local exponent schedule. -/
def mN (s : ℕ → Finset ℕ) (L : ℕ → ℕ → ℤ) (n : ℕ) : ℚ :=
  normalizer (s n) (L n)

theorem integral_mN (s : ℕ → Finset ℕ) (L : ℕ → ℕ → ℤ) (n : ℕ)
    (hlocal : LocalBounds (Family.F n) (s n) (L n)) :
    ∃ Q : Polynomial ℤ,
      Q.map (Int.castRingHom ℚ) = C (mN s L n) * Family.F n :=
  (integral_normalizer_iff (Family.F n) (s n) (L n)).mpr hlocal

/-- The compact-family cutoff requested for the arithmetic construction:
the product runs over exactly the primes p ≤ 12 n. -/
def compactNormalizer (L : ℕ → ℕ → ℤ) (n : ℕ) : ℚ :=
  normalizer (Finset.range (12*n+1)) (L n)

theorem compactNormalizer_pos (L : ℕ → ℕ → ℤ) (n : ℕ) :
    0 < compactNormalizer L n := normalizer_pos _ _

theorem compactNormalizer_valuation (L : ℕ → ℕ → ℤ) (n p : ℕ)
    [Fact p.Prime] :
    padicValRat p (compactNormalizer L n) =
      if p ≤ 12*n then -L n p else 0 := by
  simpa only [compactNormalizer, Finset.mem_range, Nat.lt_succ_iff] using
    normalizer_valuation (Finset.range (12*n+1)) (L n) p

theorem log_compactNormalizer (L : ℕ → ℕ → ℤ) (n : ℕ) :
    Real.log (compactNormalizer L n : ℝ) =
      -(∑ p ∈ (Finset.range (12*n+1)).filter Nat.Prime,
        (L n p : ℝ) * Real.log (p : ℝ)) := log_normalizer _ _

/-- Integrality for the 12n product.  The outside-prime condition is
indispensable and remains an explicit mathematical proof obligation. -/
theorem integral_compactNormalizer (L : ℕ → ℕ → ℤ) (n : ℕ)
    (hin : ∀ p : ℕ, p.Prime → p ≤ 12*n → ∀ i,
      (Family.F n).coeff i = 0 ∨ L n p ≤ padicValRat p ((Family.F n).coeff i))
    (hout : ∀ p : ℕ, p.Prime → 12*n < p → ∀ i,
      (Family.F n).coeff i = 0 ∨ 0 ≤ padicValRat p ((Family.F n).coeff i)) :
    ∃ Q : Polynomial ℤ,
      Q.map (Int.castRingHom ℚ) = C (compactNormalizer L n) * Family.F n := by
  apply integral_normalizer_of_bounds
  · intro p hp hpprime i
    have hple : p ≤ 12*n := by
      have := Finset.mem_range.mp hp
      omega
    exact hin p hpprime hple i
  · intro p hpprime hp i
    have hplt : 12*n < p := by
      have : ¬ p < 12*n+1 := fun h => hp (Finset.mem_range.mpr h)
      omega
    exact hout p hpprime hplt i

/-! An unconditional fallback: the existing common denominator written
as a finite prime product.  Its size is not claimed to be asymptotically
adequate for the desired decay estimate. -/

def denominatorSupport (f : Polynomial ℚ) : Finset ℕ :=
  (Family.commonDen f).factorization.support

def denominatorExponent (f : Polynomial ℚ) (p : ℕ) : ℤ :=
  -((Family.commonDen f).factorization p : ℤ)

theorem denominator_normalizer (f : Polynomial ℚ) :
    normalizer (denominatorSupport f) (denominatorExponent f) =
      (Family.commonDen f : ℚ) := by
  classical
  have hprime : ∀ p ∈ (Family.commonDen f).factorization.support, p.Prime := by
    intro p hp
    by_contra hnot
    exact (Finsupp.mem_support_iff.mp hp)
      (Nat.factorization_eq_zero_of_not_prime _ hnot)
  have hfilter : (Family.commonDen f).factorization.support.filter Nat.Prime =
      (Family.commonDen f).factorization.support := Finset.filter_eq_self.mpr hprime
  unfold normalizer denominatorSupport denominatorExponent
  rw [hfilter]
  simp only [neg_neg, zpow_natCast]
  have hprod := Nat.prod_factorization_pow_eq_self (Family.commonDen_pos f).ne'
  change (∏ p ∈ (Family.commonDen f).factorization.support,
    p ^ ((Family.commonDen f).factorization p)) = Family.commonDen f at hprod
  exact_mod_cast hprod

/-- A concrete integer lift exists for every index, without arithmetic
premises, using the fallback prime-product multiplier. -/
theorem family_integral_denominator_normalizer (n : ℕ) :
    ∃ Q : Polynomial ℤ,
      Q.map (Int.castRingHom ℚ) =
        C (normalizer (denominatorSupport (Family.F n))
          (denominatorExponent (Family.F n))) * Family.F n := by
  rw [denominator_normalizer]
  exact ⟨Family.intCarrier (Family.F n), Family.map_intCarrier (Family.F n)⟩

/-- The fallback also proves its complete local valuation obligations,
including all primes outside its finite support. -/
theorem family_denominator_localBounds (n : ℕ) :
    LocalBounds (Family.F n) (denominatorSupport (Family.F n))
      (denominatorExponent (Family.F n)) :=
  (integral_normalizer_iff _ _ _).mp (family_integral_denominator_normalizer n)

end

end KTheta.Normalization
