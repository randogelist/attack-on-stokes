import MasterPackage.SieveLedgerEdges_uncompiled
import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled
import MasterPackage.AffineLocalDichotomy_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.CubicSieveLateFactorEdges

open ChallengerDefinitions ArithmeticSpecialisations
open ExactSieveWindowEdges SieveLedgerEdges
open AffinePrimePowerNativeBoundV32
open AffineSingularSeriesConvergenceV34
open FiniteLocalObstruction AffineLocalDichotomy

/-!
SOURCE ONLY — UNCOMPILED.

After sieving through A, a composite v < (A+1)^3 is necessarily a
semiprime with both factors greater than A. The least factor p is
unique even for a square p^2. The remaining primality test on v can
therefore be replaced by a bounded late-semiprime exclusion.

For a fixed eligible affine system, a prime p larger than the square
of its coefficient envelope cannot divide two distinct forms at the
same start. This is a genuine disjointness improvement for the
per-prime removal count, not disjointness across different primes.
The block-count bound below uses unique affine roots, not an
independence or equidistribution assumption.

No bound guaranteeing that the remaining count is positive for
unbounded windows is claimed.
-/

/-- Cubic threshold: three prime factors exceeding A cannot fit. -/
theorem CUBIC_SURVIVOR_IS_SEMIPRIME
    (A v : ℕ) (hpass : wheelPrimeCheck A v = true)
    (hCube : v < (A + 1)^3) (hn : ¬ v.Prime) :
    ∃ p q : ℕ, A < p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧
      v = p*q ∧ p = v.minFac := by
  obtain ⟨hv, hproper⟩ :=
    (WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME A v).mp hpass
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hplt : p < v := (Nat.not_prime_iff_minFac_lt hv).mp hn
  have hpd : p ∣ v := Nat.minFac_dvd v
  have hpA : A < p := by
    by_contra h
    exact hproper p hp (le_of_not_gt h) hpd hplt
  obtain ⟨q, hEq⟩ := hpd
  have hq2 : 2 ≤ q := by
    by_contra h
    have hh : q = 0 ∨ q = 1 := by omega
    rcases hh with h0 | h1
    · rw [h0, mul_zero] at hEq
      omega
    · rw [h1, mul_one] at hEq
      omega
  have hqd : q ∣ v := ⟨p, by rw [hEq, mul_comm p q]⟩
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq2 hqd
  have hqPrime : q.Prime := by
    by_contra hqn
    let r := q.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ v := (Nat.minFac_dvd q).trans hqd
    have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrd
    have hrsq : r^2 ≤ q := Nat.minFac_sq_le_self (by omega) hqn
    have hAr : A + 1 ≤ r := (Nat.succ_le_of_lt hpA).trans hpr
    have hAq : (A+1)^2 ≤ q :=
      (Nat.pow_le_pow_left hAr 2).trans hrsq
    have hc : (A+1)^3 ≤ v := by
      rw [hEq, pow_succ]
      calc
        (A+1)^2 * (A+1) ≤ q * p := Nat.mul_le_mul hAq (Nat.succ_le_of_lt hpA)
        _ = p*q := mul_comm _ _
    exact (not_le_of_gt hCube) hc
  exact ⟨p, q, hpA, hpq, hp, hqPrime, hEq, rfl⟩

/-- All true semiprimes with both factors above A survive that wheel. -/
theorem SEMIPRIME_PASSES_EARLY_WHEEL
    (A p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hAp : A < p) (hAq : A < q) :
    wheelPrimeCheck A (p*q) = true := by
  apply (WHEEL_CHECK_IFF_NO_SMALL_PROPER_PRIME A (p*q)).mpr
  refine ⟨by have h := Nat.mul_le_mul hp.two_le hq.two_le; omega, ?_⟩
  intro r hr hrA hd _hlt
  rcases hr.dvd_mul.mp hd with hd | hd
  · have he : r = p := ((Nat.dvd_prime hp).mp hd).resolve_left hr.ne_one
    omega
  · have he : r = q := ((Nat.dvd_prime hq).mp hd).resolve_left hr.ne_one
    omega

theorem semiprime_not_prime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ¬ (p*q).Prime := by
  intro h
  have he : p = p*q :=
    ((Nat.dvd_prime h).mp (dvd_mul_right p q)).resolve_left hp.ne_one
  have hlt : p < p*q := by
    have h' := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
    simpa using h'
  omega

/-- Complete classification at the cubic threshold. -/
theorem CUBIC_WHEEL_CLASSIFICATION (A v : ℕ) (hCube : v < (A+1)^3) :
    wheelPrimeCheck A v = true ↔ v.Prime ∨
      ∃ p q : ℕ, A < p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ v = p*q := by
  constructor
  · intro h
    by_cases hp : v.Prime
    · exact Or.inl hp
    · obtain ⟨p,q,hA,hpq,hp,hq,he,_⟩ :=
        CUBIC_SURVIVOR_IS_SEMIPRIME A v h hCube hp
      exact Or.inr ⟨p,q,hA,hpq,hp,hq,he⟩
  · rintro (hp | ⟨p,q,hA,hpq,hp,hq,rfl⟩)
    · exact prime_passes_wheel A hp
    · exact SEMIPRIME_PASSES_EARLY_WHEEL A p q hp hq hA (hA.trans_le hpq)

/-- The bad starts for a single form, expressed by the two remaining
prime factors, rather than a full primality check on the form value. -/
def semiprimeFaultStarts (S : FiniteAffineSystem) (L : AffineForm)
    (A R X : ℕ) : Finset ℕ := by
  classical
  exact (sievedStarts S A R X).filter (fun n =>
    ∃ p q : ℕ, A < p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ L.eval n = p*q)

def semiprimeRemoval (S : FiniteAffineSystem) (A R X : ℕ) : Finset ℕ :=
  S.forms.biUnion (fun L => semiprimeFaultStarts S L A R X)

theorem semiprimeRemoval_subset (S : FiniteAffineSystem) (A R X : ℕ) :
    semiprimeRemoval S A R X ⊆ sievedStarts S A R X := by
  intro n hn
  obtain ⟨L, hL, hnL⟩ := Finset.mem_biUnion.mp hn
  exact (Finset.mem_filter.mp hnL).1

theorem FINAL_SIEVE_EQ_CUBIC_SURVIVORS_MINUS_SEMIPRIMES
    (S : FiniteAffineSystem) (A R X : ℕ)
    (hCube : affineEnvelopeCoefficient S * (X+1) < (A+1)^3) :
    sievedStarts S (finalCutoff S X) R X =
      sievedStarts S A R X \ semiprimeRemoval S A R X := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    have hprime := (AFFINE_WHEEL_IFF_PRIME_PATTERN S (finalCutoff S X) n
      (fun L hL => sqrt_eval_le_finalCutoff S L hL n X (Finset.mem_Icc.mp hi).2)).mp hp
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨hi,(affineWheelCheck_iff S A n).mpr
        (fun L hL => prime_passes_wheel A (hprime L hL))⟩, ?_⟩
    intro hb
    obtain ⟨L,hL,hbL⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨_,p,q,_,_,hp,hq,he⟩ := Finset.mem_filter.mp hbL
    have hh := hprime L hL
    rw [he] at hh
    exact semiprime_not_prime p q hp hq hh
  · intro hn
    obtain ⟨hpass,hnot⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hi,hcheck⟩ := Finset.mem_filter.mp hpass
    have hprime : S.PrimePatternAt n := by
      intro L hL
      have hLc : L.eval n < (A+1)^3 :=
        (affine_eval_le_envelope S L hL n X (Finset.mem_Icc.mp hi).2).trans_lt hCube
      have hLpass := (affineWheelCheck_iff S A n).mp hcheck L hL
      rcases (CUBIC_WHEEL_CLASSIFICATION A (L.eval n) hLc).mp hLpass with hp | hb
      · exact hp
      · exact False.elim (hnot (Finset.mem_biUnion.mpr
          ⟨L,hL,Finset.mem_filter.mpr ⟨hpass,hb⟩⟩))
    exact Finset.mem_filter.mpr ⟨hi,
      (affineWheelCheck_iff S (finalCutoff S X) n).mpr
        (fun L hL => prime_passes_wheel _ (hprime L hL))⟩

theorem CUBIC_SIEVE_EXACT_COUNT
    (S : FiniteAffineSystem) (A R X : ℕ)
    (hCube : affineEnvelopeCoefficient S * (X+1) < (A+1)^3) :
    affineTailPrimePatternCount S R X =
      sieveCount S A R X - (semiprimeRemoval S A R X).card := by
  rw [← FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT]
  unfold sieveCount
  rw [FINAL_SIEVE_EQ_CUBIC_SURVIVORS_MINUS_SEMIPRIMES S A R X hCube,
    Finset.card_sdiff_of_subset (semiprimeRemoval_subset S A R X)]

/-- A one-sided sufficient certificate obtained by ignoring overlaps
between semiprime faults of different affine forms. -/
theorem CUBIC_SEMIPRIME_UNION_LOWER_BOUND
    (S : FiniteAffineSystem) (A R X : ℕ)
    (hCube : affineEnvelopeCoefficient S * (X+1) < (A+1)^3) :
    sieveCount S A R X -
      (∑ L ∈ S.forms, (semiprimeFaultStarts S L A R X).card) ≤
      affineTailPrimePatternCount S R X := by
  rw [CUBIC_SIEVE_EXACT_COUNT S A R X hCube]
  have h : (semiprimeRemoval S A R X).card ≤
      ∑ L ∈ S.forms, (semiprimeFaultStarts S L A R X).card :=
    Finset.card_biUnion_le
  omega

/-! A sharper structural description at each individual late prime. -/

def formDivisorStarts (S : FiniteAffineSystem) (L : AffineForm)
    (A R X p : ℕ) : Finset ℕ :=
  (sievedStarts S A R X).filter (fun n =>
    p ∣ L.eval n ∧ p < L.eval n)

theorem properDivisorStarts_eq_form_union
    (S : FiniteAffineSystem) (A R X p : ℕ) :
    properDivisorStarts S A R X p =
      S.forms.biUnion (fun L => formDivisorStarts S L A R X p) := by
  classical
  ext n
  rw [mem_properDivisorStarts_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn,L,hL,hd,hlt⟩
    exact ⟨L,hL,Finset.mem_filter.mpr ⟨hn,hd,hlt⟩⟩
  · rintro ⟨L,hL,hn⟩
    obtain ⟨hs,hd,hlt⟩ := Finset.mem_filter.mp hn
    exact ⟨hs,L,hL,hd,hlt⟩

/-- At sufficiently large primes, different forms cannot share a
root at any start, even before imposing the earlier sieve. -/
theorem LARGE_PRIME_FORM_REMOVALS_DISJOINT
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (A R X p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
    (S.forms : Set AffineForm).PairwiseDisjoint
      (fun L => formDivisorStarts S L A R X p) := by
  intro L hL K hK hne
  apply Finset.disjoint_left.mpr
  intro n hnL hnK
  have hLd := (Finset.mem_filter.mp hnL).2.1
  have hKd := (Finset.mem_filter.mp hnK).2.1
  exact hne (affine_eq_of_common_large_prime_root S hS L K hL hK p n hp hLarge
    (Nat.dvd_iff_mod_eq_zero.mp hLd) (Nat.dvd_iff_mod_eq_zero.mp hKd))

theorem LARGE_PRIME_REMOVAL_COUNT_EQ_FORM_SUM
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (A R X p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
    (properDivisorStarts S A R X p).card =
      ∑ L ∈ S.forms, (formDivisorStarts S L A R X p).card := by
  rw [properDivisorStarts_eq_form_union]
  exact Finset.card_biUnion
    (LARGE_PRIME_FORM_REMOVALS_DISJOINT S hS A R X p hp hLarge)

/-- At most one root per quotient block for a primitive affine form.
This remains true after intersection with any earlier sieve. -/
theorem FORM_REMOVAL_COUNT_LE_QUOTIENT_BLOCKS
    (S : FiniteAffineSystem) (hS : S.Admissible)
    (L : AffineForm) (hL : L ∈ S.forms)
    (A R X p : ℕ) (hp : p.Prime) :
    (formDivisorStarts S L A R X p).card ≤ X/p + 1 - R/p := by
  classical
  let s := formDivisorStarts S L A R X p
  let t := Finset.Icc (R/p) (X/p)
  have hmap : Set.MapsTo (fun n : ℕ => n/p) (s : Set ℕ) (t : Set ℕ) := by
    intro n hn
    have hi := Finset.mem_Icc.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    exact Finset.mem_Icc.mpr
      ⟨Nat.div_le_div_right hi.1,Nat.div_le_div_right hi.2⟩
  have hinj : Set.InjOn (fun n : ℕ => n/p) (s : Set ℕ) := by
    intro n hn m hm he
    have hnd := (Finset.mem_filter.mp hn).2.1
    have hmd := (Finset.mem_filter.mp hm).2.1
    have hnr : L.eval (n%p) % p = 0 := by
      rw [affine_eval_mod_start]
      exact Nat.dvd_iff_mod_eq_zero.mp hnd
    have hmr : L.eval (m%p) % p = 0 := by
      rw [affine_eval_mod_start]
      exact Nat.dvd_iff_mod_eq_zero.mp hmd
    have hres := root_unique_of_primitive L (affine_coefficients_coprime S hS L hL)
      p (n%p) (m%p) hp (Nat.mod_lt n hp.pos) (Nat.mod_lt m hp.pos) hnr hmr
    have hn' := Nat.mod_add_div n p
    have hm' := Nat.mod_add_div m p
    change n/p = m/p at he
    rw [hres,he] at hn'
    omega
  have h := Finset.card_le_card_of_injOn (fun n : ℕ => n/p) hmap hinj
  simpa [s,t,Nat.card_Icc] using h

/-- Explicit finite bound on a late prime's removal count. No distribution
of surviving starts across the quotient blocks is assumed. -/
theorem LARGE_PRIME_REMOVAL_BLOCK_BOUND
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (A R X p : ℕ) (hp : p.Prime)
    (hLarge : affineEnvelopeCoefficient S ^ 2 < p) :
    (properDivisorStarts S A R X p).card ≤
      S.forms.card * (X/p + 1 - R/p) := by
  rw [LARGE_PRIME_REMOVAL_COUNT_EQ_FORM_SUM S hS A R X p hp hLarge]
  calc
    _ ≤ ∑ L ∈ S.forms, (X/p + 1 - R/p) :=
      Finset.sum_le_sum (fun L hL =>
        FORM_REMOVAL_COUNT_LE_QUOTIENT_BLOCKS S hS.2.2 L hL A R X p hp)
    _ = _ := by simp

/-- The arithmetic sum is a conservative certificate, not an asserted
asymptotic lower bound. In particular it can be vacuous on long ranges. -/
theorem LATE_PRIME_BLOCK_BUDGET_TO_PATTERN
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (A R X : ℕ) (hA : affineEnvelopeCoefficient S ^ 2 ≤ A)
    (hBudget : (∑ p ∈ latePrimes A (finalCutoff S X),
        S.forms.card * (X/p + 1 - R/p)) < sieveCount S A R X) :
    ∃ n : ℕ, R ≤ n ∧ n ≤ X ∧ S.PrimePatternAt n := by
  apply POSITIVE_WHEEL_INCIDENCE_MARGIN_TO_PATTERN S A R X
  refine lt_of_le_of_lt ?_ hBudget
  unfold lateIncidenceCount
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hp
  exact LARGE_PRIME_REMOVAL_BLOCK_BOUND S hS A R X p hprime
    (lt_of_le_of_lt hA (by have := (Finset.mem_Icc.mp hi).1; omega))

end MasterPackage.CubicSieveLateFactorEdges

#print axioms MasterPackage.CubicSieveLateFactorEdges.CUBIC_SURVIVOR_IS_SEMIPRIME
#print axioms MasterPackage.CubicSieveLateFactorEdges.CUBIC_WHEEL_CLASSIFICATION
#print axioms MasterPackage.CubicSieveLateFactorEdges.CUBIC_SIEVE_EXACT_COUNT
#print axioms MasterPackage.CubicSieveLateFactorEdges.CUBIC_SEMIPRIME_UNION_LOWER_BOUND
#print axioms MasterPackage.CubicSieveLateFactorEdges.LARGE_PRIME_REMOVAL_COUNT_EQ_FORM_SUM
#print axioms MasterPackage.CubicSieveLateFactorEdges.FORM_REMOVAL_COUNT_LE_QUOTIENT_BLOCKS
#print axioms MasterPackage.CubicSieveLateFactorEdges.LATE_PRIME_BLOCK_BUDGET_TO_PATTERN
