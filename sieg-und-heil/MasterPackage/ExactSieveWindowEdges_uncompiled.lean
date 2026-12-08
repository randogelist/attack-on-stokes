import MasterPackage.AffinePrimePowerNativeBoundV32
import MasterPackage.DicksonExact
import MasterPackage.GoldbachExact
import MasterPackage.GoldbachSectorGPRib
import Mathlib.Data.Nat.Prime.Factorial

set_option autoImplicit false

open scoped BigOperators

namespace MasterPackage.ExactSieveWindowEdges

open ChallengerDefinitions ArithmeticSpecialisations
open AffinePrimePowerNativeBoundV32 DicksonExact GoldbachExact GoldbachSectorGPRib

/-!
SOURCE ONLY — UNCOMPILED.

A literal finite sieve for the affine and Goldbach sectors. The same
cutoff B tests every value in a finite bounded window. Values at most B
are checked separately, so a prime equal to a sieving prime is NEVER
incorrectly removed. For values above B, coprimality with B! is exact
once sqrt(value) <= B.

The factorial is a mathematical wheel encoding, not a recommended
large-scale implementation. A direct modular sieve can avoid its size.
No real target slopes, logarithms, singular series, or spectral input
enter the executable finite counts.

At an intermediate cutoff, each surviving composite has a prime
factor between the intermediate and final cutoffs. The union of these
late-prime exclusions gives the exact remaining removal; the sum of
their cardinalities gives a conservative lower-bound certificate.
-/

/-- Executable bounded-wheel predicate with an explicit small-value branch. -/
def wheelPrimeCheck (B v : ℕ) : Bool :=
  if v ≤ B then decide (2 ≤ v ∧ v.minFac = v)
  else decide (2 ≤ v ∧ Nat.Coprime v B.factorial)

theorem prime_passes_wheel (B : ℕ) {v : ℕ} (hv : v.Prime) :
    wheelPrimeCheck B v = true := by
  by_cases h : v ≤ B
  · simp [wheelPrimeCheck, h, hv.two_le, hv.minFac_eq]
  · have hc : Nat.Coprime v B.factorial :=
      hv.coprime_iff_not_dvd.mpr (fun hd =>
        h ((hv.dvd_factorial).mp hd))
    simp [wheelPrimeCheck, h, hv.two_le, hc]

/-- At the final square-root cutoff the bounded-wheel check is exact. -/
theorem WHEEL_CHECK_IFF_PRIME (B v : ℕ) (hB : v.sqrt ≤ B) :
    wheelPrimeCheck B v = true ↔ v.Prime := by
  constructor
  · intro h
    by_cases hsmall : v ≤ B
    · have hp : 2 ≤ v ∧ v.minFac = v := by
        simpa [wheelPrimeCheck, hsmall] using h
      exact Nat.prime_def_minFac.mpr hp
    · have hp : 2 ≤ v ∧ Nat.Coprime v B.factorial := by
        simpa [wheelPrimeCheck, hsmall] using h
      by_contra hn
      have hv1 : v ≠ 1 := by omega
      have hpmin : Nat.Prime v.minFac := Nat.minFac_prime hv1
      have hmin : v.minFac ≤ B :=
        (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)).trans hB
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨v.minFac, hpmin, Nat.minFac_dvd v, hpmin.dvd_factorial.mpr hmin⟩) hp.2
  · exact prime_passes_wheel B

/-- A composite that passed an earlier wheel must have a proper prime
divisor strictly beyond that earlier cutoff. -/
theorem surviving_composite_has_late_prime
    (A B v : ℕ) (hB : v.sqrt ≤ B)
    (hpass : wheelPrimeCheck A v = true) (hn : ¬ v.Prime) :
    ∃ p : ℕ, A < p ∧ p ≤ B ∧ p.Prime ∧ p ∣ v ∧ p < v := by
  have ha : ¬ v ≤ A := by
    intro hs
    have hp : 2 ≤ v ∧ v.minFac = v := by
      simpa [wheelPrimeCheck, hs] using hpass
    exact hn (Nat.prime_def_minFac.mpr hp)
  have hc : 2 ≤ v ∧ Nat.Coprime v A.factorial := by
    simpa [wheelPrimeCheck, ha] using hpass
  have hv1 : v ≠ 1 := by omega
  have hp : v.minFac.Prime := Nat.minFac_prime hv1
  have hmin : v.minFac ≤ B :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)).trans hB
  have hlate : A < v.minFac := by
    by_contra h
    have hle : v.minFac ≤ A := le_of_not_gt h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨v.minFac, hp, Nat.minFac_dvd v, hp.dvd_factorial.mpr hle⟩) hc.2
  exact ⟨v.minFac, hlate, hmin, hp, Nat.minFac_dvd v,
    (Nat.not_prime_iff_minFac_lt hc.1).mp hn⟩

/-- All tests are finite, with decidable predicates on a finset. -/
def affineWheelCheck (S : FiniteAffineSystem) (B n : ℕ) : Bool :=
  decide ((S.forms.filter
    (fun L => wheelPrimeCheck B (L.eval n) = false)).card = 0)

theorem affineWheelCheck_iff (S : FiniteAffineSystem) (B n : ℕ) :
    affineWheelCheck S B n = true ↔
      ∀ L ∈ S.forms, wheelPrimeCheck B (L.eval n) = true := by
  unfold affineWheelCheck
  rw [decide_eq_true_eq, Finset.card_filter_eq_zero_iff]
  constructor
  · intro h L hL
    cases he : wheelPrimeCheck B (L.eval n)
    · exact False.elim (h L hL he)
    · rfl
  · intro h L hL
    simp [h L hL]

def sievedStarts (S : FiniteAffineSystem) (B R X : ℕ) : Finset ℕ :=
  (Finset.Icc R X).filter (fun n => affineWheelCheck S B n = true)

def sieveCount (S : FiniteAffineSystem) (B R X : ℕ) : ℕ :=
  (sievedStarts S B R X).card

/-- A common exact final cutoff from the already present affine envelope. -/
def finalCutoff (S : FiniteAffineSystem) (X : ℕ) : ℕ :=
  Nat.sqrt (affineEnvelopeCoefficient S * (X + 1))

theorem sqrt_eval_le_finalCutoff
    (S : FiniteAffineSystem) (L : AffineForm) (hL : L ∈ S.forms)
    (n X : ℕ) (hn : n ≤ X) :
    (L.eval n).sqrt ≤ finalCutoff S X :=
  Nat.sqrt_le_sqrt (affine_eval_le_envelope S L hL n X hn)

theorem AFFINE_WHEEL_IFF_PRIME_PATTERN
    (S : FiniteAffineSystem) (B n : ℕ)
    (hB : ∀ L ∈ S.forms, (L.eval n).sqrt ≤ B) :
    affineWheelCheck S B n = true ↔ S.PrimePatternAt n := by
  rw [affineWheelCheck_iff]
  constructor
  · intro h L hL
    exact (WHEEL_CHECK_IFF_PRIME B (L.eval n) (hB L hL)).mp (h L hL)
  · intro h L hL
    exact prime_passes_wheel B (h L hL)

theorem FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT
    (S : FiniteAffineSystem) (R X : ℕ) :
    sieveCount S (finalCutoff S X) R X = affineTailPrimePatternCount S R X := by
  classical
  unfold sieveCount sievedStarts affineTailPrimePatternCount
  congr 1
  ext n
  constructor
  · intro hn
    obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hI,
      (AFFINE_WHEEL_IFF_PRIME_PATTERN S (finalCutoff S X) n
        (fun L hL => sqrt_eval_le_finalCutoff S L hL n X (Finset.mem_Icc.mp hI).2)).mp hp⟩
  · intro hn
    obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hI,
      (affineWheelCheck_iff S (finalCutoff S X) n).mpr
        (fun L hL => prime_passes_wheel _ (hp L hL))⟩

theorem FINAL_SIEVE_POS_IFF_WINDOW_HIT
    (S : FiniteAffineSystem) (R X : ℕ) :
    0 < sieveCount S (finalCutoff S X) R X ↔
      ∃ n : ℕ, R ≤ n ∧ n ≤ X ∧ S.PrimePatternAt n := by
  classical
  rw [FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT, affineTailPrimePatternCount]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Finset.card_pos.mp h
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hn
    exact ⟨n, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, hp⟩
  · rintro ⟨n, hnR, hnX, hp⟩
    exact Finset.card_pos.mpr
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnR, hnX⟩, hp⟩⟩

def latePrimes (A B : ℕ) : Finset ℕ :=
  (Finset.Icc (A + 1) B).filter Nat.Prime

/-- Exclude a start only for a PROPER divisor; equality with p is safe. -/
def properDivisorStarts (S : FiniteAffineSystem) (A R X p : ℕ) : Finset ℕ :=
  (sievedStarts S A R X).filter (fun n =>
    0 < (S.forms.filter (fun L => p ∣ L.eval n ∧ p < L.eval n)).card)

theorem mem_properDivisorStarts_iff
    (S : FiniteAffineSystem) (A R X p n : ℕ) :
    n ∈ properDivisorStarts S A R X p ↔
      n ∈ sievedStarts S A R X ∧
        ∃ L ∈ S.forms, p ∣ L.eval n ∧ p < L.eval n := by
  unfold properDivisorStarts
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hn, hc⟩
    obtain ⟨L, hL⟩ := Finset.card_pos.mp hc
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hL
    exact ⟨hn, L, hm, hd⟩
  · rintro ⟨hn, L, hL, hd⟩
    exact ⟨hn, Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hd⟩⟩⟩

def lateRemovalSet (S : FiniteAffineSystem) (A B R X : ℕ) : Finset ℕ :=
  (latePrimes A B).biUnion (properDivisorStarts S A R X)

theorem lateRemoval_subset (S : FiniteAffineSystem) (A B R X : ℕ) :
    lateRemovalSet S A B R X ⊆ sievedStarts S A R X := by
  intro n hn
  obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp hn
  exact ((mem_properDivisorStarts_iff S A R X p n).mp hnp).1

/-- Exact late-prime union identity: overlapping eliminations are counted once. -/
theorem FINAL_SIEVE_EQ_PARTIAL_MINUS_LATE_UNION
    (S : FiniteAffineSystem) (A R X : ℕ) :
    sievedStarts S (finalCutoff S X) R X =
      sievedStarts S A R X \ lateRemovalSet S A (finalCutoff S X) R X := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hn
    have hprime := (AFFINE_WHEEL_IFF_PRIME_PATTERN S (finalCutoff S X) n
      (fun L hL => sqrt_eval_le_finalCutoff S L hL n X (Finset.mem_Icc.mp hi).2)).mp hp
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hi, (affineWheelCheck_iff S A n).mpr
      (fun L hL => prime_passes_wheel A (hprime L hL))⟩, ?_⟩
    intro hbad
    obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp hbad
    have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
    obtain ⟨_, L, hL, hd, hlt⟩ :=
      (mem_properDivisorStarts_iff S A R X p n).mp hnp
    exact (Nat.prime_def_lt'.mp (hprime L hL)).2 p hpprime.two_le hlt hd
  · intro hn
    obtain ⟨hpartial, hnot⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hpartial
    have hprime : S.PrimePatternAt n := by
      intro L hL
      by_contra hbad
      have hpass := (affineWheelCheck_iff S A n).mp hp L hL
      obtain ⟨p, hAp, hpB, hpprime, hpdvd, hplt⟩ :=
        surviving_composite_has_late_prime A (finalCutoff S X) (L.eval n)
          (sqrt_eval_le_finalCutoff S L hL n X (Finset.mem_Icc.mp hi).2)
          hpass hbad
      apply hnot
      apply Finset.mem_biUnion.mpr
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpB⟩, hpprime⟩, ?_⟩
      exact (mem_properDivisorStarts_iff S A R X p n).mpr
        ⟨hpartial, L, hL, hpdvd, hplt⟩
    exact Finset.mem_filter.mpr ⟨hi, (affineWheelCheck_iff S (finalCutoff S X) n).mpr
      (fun L hL => prime_passes_wheel _ (hprime L hL))⟩

theorem EXACT_LATE_REMOVAL_COUNT
    (S : FiniteAffineSystem) (A R X : ℕ) :
    affineTailPrimePatternCount S R X =
      sieveCount S A R X - (lateRemovalSet S A (finalCutoff S X) R X).card := by
  rw [← FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT]
  unfold sieveCount
  rw [FINAL_SIEVE_EQ_PARTIAL_MINUS_LATE_UNION,
    Finset.card_sdiff_of_subset (lateRemoval_subset S A (finalCutoff S X) R X)]

def lateIncidenceCount (S : FiniteAffineSystem) (A B R X : ℕ) : ℕ :=
  ∑ p ∈ latePrimes A B, (properDivisorStarts S A R X p).card

/-- Union bound may overcount the removals, so this is one-sided only. -/
theorem LATE_INCIDENCE_COUNT_LOWER_BOUND
    (S : FiniteAffineSystem) (A R X : ℕ) :
    sieveCount S A R X - lateIncidenceCount S A (finalCutoff S X) R X ≤
      affineTailPrimePatternCount S R X := by
  rw [EXACT_LATE_REMOVAL_COUNT S A R X]
  apply Nat.sub_le_sub_left
  unfold lateIncidenceCount lateRemovalSet
  exact Finset.card_biUnion_le

theorem POSITIVE_WHEEL_INCIDENCE_MARGIN_TO_PATTERN
    (S : FiniteAffineSystem) (A R X : ℕ)
    (h : lateIncidenceCount S A (finalCutoff S X) R X < sieveCount S A R X) :
    ∃ n : ℕ, R ≤ n ∧ n ≤ X ∧ S.PrimePatternAt n := by
  apply (FINAL_SIEVE_POS_IFF_WINDOW_HIT S R X).mp
  rw [FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT]
  exact (Nat.sub_pos_of_lt h).trans_le (LATE_INCIDENCE_COUNT_LOWER_BOUND S A R X)

/-- Exact cofinal finite integer criterion, with no spectral inputs. -/
theorem DICKSON_IFF_FINAL_SIEVE_POSITIVITY :
    FiniteAffineSystem.DicksonConjecture ↔
      ∀ S : FiniteAffineSystem, S.Eligible →
        ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧ 0 < sieveCount S (finalCutoff S X) R X := by
  rw [DICKSON_IFF_AFFINE_TAIL_PRIME_COUNT_POSITIVE]
  simp only [AffineTailPrimeCountPositiveSector, FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT]

/-- Goldbach uses the same wheel, without logarithmic weights. -/
def goldbachWheelPairs (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p =>
    wheelPrimeCheck N.sqrt p = true ∧ wheelPrimeCheck N.sqrt (N - p) = true)

theorem GOLDBACH_WHEEL_POS_IFF_PAIR (N : ℕ) :
    0 < (goldbachWheelPairs N).card ↔ GoldbachConjecture.FiniteCore.HasPrimePair N := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp h
    obtain ⟨hi, ha, hb⟩ := Finset.mem_filter.mp hp
    have hpN : p ≤ N := by
      have hh := Finset.mem_range.mp hi
      omega
    exact ⟨p, N-p,
      (WHEEL_CHECK_IFF_PRIME N.sqrt p (Nat.sqrt_le_sqrt hpN)).mp ha,
      (WHEEL_CHECK_IFF_PRIME N.sqrt (N-p)
        (Nat.sqrt_le_sqrt (Nat.sub_le N p))).mp hb, by omega⟩
  · rintro ⟨p, q, hp, hq, hpq⟩
    have hpN : p ≤ N := by omega
    have hsub : N-p = q := by omega
    apply Finset.card_pos.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩⟩
    · exact prime_passes_wheel _ hp
    · rw [hsub]
      exact prime_passes_wheel _ hq

def goldbachWheelFailures (R : ℕ) : ℕ :=
  ((Finset.Icc 4 R).filter (fun N =>
    2 ∣ N ∧ (goldbachWheelPairs N).card = 0)).card

theorem GOLDBACH_WHEEL_FAILURES_ZERO_IFF_PREFIX (R : ℕ) :
    goldbachWheelFailures R = 0 ↔ GoldbachValidUpTo R := by
  unfold goldbachWheelFailures
  rw [Finset.card_filter_eq_zero_iff]
  constructor
  · intro h N hNR h4 he
    have hn : (goldbachWheelPairs N).card ≠ 0 := by
      intro hz
      exact h N (Finset.mem_Icc.mpr ⟨h4, hNR⟩) ⟨he, hz⟩
    exact weightedCount_pos_of_hasPrimePair
      ((GOLDBACH_WHEEL_POS_IFF_PAIR N).mp (Nat.pos_of_ne_zero hn))
  · intro h N hN hbad
    obtain ⟨he, hz⟩ := hbad
    obtain ⟨h4, hNR⟩ := Finset.mem_Icc.mp hN
    have hp := GoldbachConjecture.FiniteCore.pair_of_weightedCount_pos
      (h N hNR h4 he)
    have hc := (GOLDBACH_WHEEL_POS_IFF_PAIR N).mpr hp
    omega

end MasterPackage.ExactSieveWindowEdges

#print axioms MasterPackage.ExactSieveWindowEdges.WHEEL_CHECK_IFF_PRIME
#print axioms MasterPackage.ExactSieveWindowEdges.FINAL_SIEVE_COUNT_EQ_LITERAL_AFFINE_COUNT
#print axioms MasterPackage.ExactSieveWindowEdges.EXACT_LATE_REMOVAL_COUNT
#print axioms MasterPackage.ExactSieveWindowEdges.LATE_INCIDENCE_COUNT_LOWER_BOUND
#print axioms MasterPackage.ExactSieveWindowEdges.DICKSON_IFF_FINAL_SIEVE_POSITIVITY
#print axioms MasterPackage.ExactSieveWindowEdges.GOLDBACH_WHEEL_FAILURES_ZERO_IFF_PREFIX
