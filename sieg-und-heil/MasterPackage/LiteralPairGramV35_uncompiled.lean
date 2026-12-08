import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.LiteralPairGramV35

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineTailTwinReductionV30
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineSingularSeriesPositivityV33
open AffineSingularSeriesConvergenceV34
open AffineCorrelationSectorGPRib
open SectorIdentity
open GPTraceMomentRib

attribute [local instance] Classical.propDecidable

/-!
# V35: literal pair GP and prime-only log mass

The pair law uses the inclusive start cutoff [1,X] and fixed gap d.
It is a restriction of the full affine correlation law, not equivalent
to the all-orders affine law. No analytic two-point estimate is asserted.

All named conclusions are source candidates, not native-checked.
-/

def pairWeight (d n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n *
    ArithmeticFunction.vonMangoldt (n + d)

def pairWeightedMass (d X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, pairWeight d n

def pairPrimeAt (d n : ℕ) : Prop :=
  n.Prime ∧ (n+d).Prime

def pairPrimeLogMass (d X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X,
    if pairPrimeAt d n then Real.log (n : ℝ) * Real.log (n+d : ℕ) else 0

def pairSingularConstant (d : ℕ) : ℝ :=
  (pairPattern d).singularSeries

def LiteralPairLaw (d : ℕ) : Prop :=
  Tendsto (fun X : ℕ => pairWeightedMass d X / (X : ℝ))
    atTop (𝓝 (pairSingularConstant d))

def LiteralAllEvenPairLaws : Prop :=
  ∀ d : ℕ, 0 < d → 2 ∣ d → LiteralPairLaw d

/-- Distinct shifts have two distinct affine forms. -/
theorem pair_forms (d : ℕ) :
    (pairPattern d).toAffineSystem.forms =
      ({⟨1,0⟩, ⟨1,d⟩} : Finset AffineForm) := by
  ext L
  simp only [ShiftPattern.toAffineSystem, pairPattern, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨d, Or.inr rfl, rfl⟩

theorem pair_nonempty (d : ℕ) : (pairPattern d).Nonempty := by
  simp [ShiftPattern.Nonempty, pairPattern]

/-- Every positive even pair gap is locally admissible. -/
theorem pair_admissible_even (d : ℕ) (he : 2 ∣ d) :
    (pairPattern d).Admissible := by
  intro p hp
  have hp2 := hp.two_le
  have hchoose : ∃ r : ℕ, r < p ∧ r % p ≠ 0 ∧ (r+d) % p ≠ 0 := by
    by_cases h : p = 2
    · subst p
      obtain ⟨q, rfl⟩ := he
      refine ⟨1, by decide, by decide, ?_⟩
      omega
    · have hp3 : 3 ≤ p := by omega
      by_cases h1 : (1+d) % p = 0
      · refine ⟨2, by omega, ?_, ?_⟩
        · rw [Nat.mod_eq_of_lt (by omega : 2 < p)]
          decide
        · intro h2
          have hEq : Nat.ModEq p (1+d) (2+d) := h1.trans h2.symm
          have h12 := Nat.ModEq.add_right_cancel' d hEq
          change 1 % p = 2 % p at h12
          rw [Nat.mod_eq_of_lt (by omega : 1 < p),
            Nat.mod_eq_of_lt (by omega : 2 < p)] at h12
          omega
      · refine ⟨1, by omega, ?_, h1⟩
        rw [Nat.mod_eq_of_lt hp.one_lt]
        decide
  obtain ⟨r, hr, h0, hd⟩ := hchoose
  refine ⟨r, hr, ?_⟩
  intro L hL
  change L ∈ (pairPattern d).toAffineSystem.forms at hL
  rw [pair_forms] at hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl
  · simpa [AffineForm.eval] using h0
  · simpa [AffineForm.eval] using hd

theorem pair_eligible_even (d : ℕ) (he : 2 ∣ d) :
    (pairPattern d).toAffineSystem.Eligible :=
  shiftPattern_eligible (pairPattern d) (pair_nonempty d)
    (pair_admissible_even d he)

theorem pair_mangoldtProduct_eq (d n : ℕ) (hd : 0 < d) :
    (pairPattern d).toAffineSystem.mangoldtProduct n = pairWeight d n := by
  classical
  unfold FiniteAffineSystem.mangoldtProduct pairWeight
  rw [pair_forms]
  have hne : (⟨1,0⟩ : AffineForm) ≠ ⟨1,d⟩ := by
    intro he
    have h0d : (0 : ℕ) = d := by
      simpa using congrArg AffineForm.intercept he
    exact (Nat.ne_of_gt hd) h0d.symm
  rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton]
  simp [AffineForm.eval]

theorem pair_weightedCorrelation_eq (d X : ℕ) (hd : 0 < d) :
    (pairPattern d).weightedCorrelation X = pairWeightedMass d X := by
  unfold ShiftPattern.weightedCorrelation FiniteAffineSystem.weightedCorrelation
    pairWeightedMass
  exact Finset.sum_congr rfl (fun n _ => pair_mangoldtProduct_eq d n hd)

theorem pair_primePattern_iff (d n : ℕ) :
    (pairPattern d).toAffineSystem.PrimePatternAt n ↔ pairPrimeAt d n := by
  unfold FiniteAffineSystem.PrimePatternAt pairPrimeAt
  rw [pair_forms]
  constructor
  · intro h
    constructor
    · simpa [AffineForm.eval] using h ⟨1,0⟩ (by simp)
    · simpa [AffineForm.eval] using h ⟨1,d⟩ (by simp)
  · rintro ⟨h0, hd'⟩ L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with hL | hL
    · subst L
      simpa [AffineForm.eval] using h0
    · subst L
      simpa [AffineForm.eval] using hd'

theorem pair_primePatternMass_eq (d X : ℕ) (hd : 0 < d) :
    affinePrimePatternMass (pairPattern d).toAffineSystem 1 X =
      pairPrimeLogMass d X := by
  classical
  unfold affinePrimePatternMass pairPrimeLogMass
  apply Finset.sum_congr rfl
  intro n _hn
  rw [pair_primePattern_iff]
  by_cases hp : pairPrimeAt d n
  · rw [if_pos hp, if_pos hp, pair_mangoldtProduct_eq d n hd]
    unfold pairWeight
    exact congrArg₂ (· * ·)
      (ArithmeticFunction.vonMangoldt_apply_prime hp.1)
      (ArithmeticFunction.vonMangoldt_apply_prime hp.2)
  · simp [hp]

/-- The gap law is exactly the literal normalized affine pair law. -/
theorem LITERAL_PAIR_LAW_IFF_SHIFT_PATTERN_LAW
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) :
    LiteralPairLaw d ↔ ShiftPatternLaw (pairPattern d) := by
  constructor
  · intro h _hne _hadm
    refine ⟨ELIGIBLE_SINGULAR_SERIES_CONVERGES
      (pairPattern d).toAffineSystem (pair_eligible_even d he), ?_⟩
    unfold LiteralPairLaw pairSingularConstant at h
    simpa only [pair_weightedCorrelation_eq d _ hd] using h
  · intro h
    have hlim := (h (pair_nonempty d) (pair_admissible_even d he)).2
    unfold LiteralPairLaw pairSingularConstant
    simpa only [pair_weightedCorrelation_eq d _ hd] using hlim

theorem LITERAL_ALL_EVEN_PAIR_LAWS_IFF_PAIR_SECTOR :
    LiteralAllEvenPairLaws ↔ PrimePairSector := by
  constructor
  · intro h d hd he
    exact (LITERAL_PAIR_LAW_IFF_SHIFT_PATTERN_LAW d hd he).mp (h d hd he)
  · intro h d hd he
    exact (LITERAL_PAIR_LAW_IFF_SHIFT_PATTERN_LAW d hd he).mpr (h d hd he)

theorem LITERAL_TWIN_PAIR_LAW_IFF_TWIN_SECTOR :
    LiteralPairLaw 2 ↔ TwinPairSector :=
  LITERAL_PAIR_LAW_IFF_SHIFT_PATTERN_LAW 2 (by decide) (by decide)

/-- The weighted law and the prime-only logarithmically weighted law
    are equivalent after removal of all proper prime-power contributions.
    This is not yet a theorem about unweighted pair counts. -/
theorem LITERAL_PAIR_WEIGHTED_IFF_PRIME_LOG_LAW
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) :
    LiteralPairLaw d ↔
      Tendsto (fun X : ℕ => pairPrimeLogMass d X / (X : ℝ))
        atTop (𝓝 (pairSingularConstant d)) := by
  let S := (pairPattern d).toAffineSystem
  have hSlopes : S.PositiveSlopes := (pair_eligible_even d he).2.1
  constructor
  · intro h
    change Tendsto (fun X : ℕ => pairWeightedMass d X / (X : ℝ))
      atTop (𝓝 (pairSingularConstant d)) at h
    have hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
        atTop (𝓝 (pairSingularConstant d)) := by
      change Tendsto (fun X : ℕ => (pairPattern d).weightedCorrelation X / (X : ℝ))
        atTop (𝓝 (pairSingularConstant d))
      simpa only [pair_weightedCorrelation_eq d _ hd] using h
    have hPrime := primePatternMass_normalized_limit S hSlopes hCorr
    simpa only [S, pair_primePatternMass_eq d _ hd] using hPrime
  · intro h
    have hPrime : Tendsto
        (fun X : ℕ => affinePrimePatternMass S 1 X / (X : ℝ))
        atTop (𝓝 (pairSingularConstant d)) := by
      simpa only [S, pair_primePatternMass_eq d _ hd] using h
    have hc := NATIVE_AFFINE_CONTAMINATION_VANISHES S hSlopes
    have heq : (fun X : ℕ => pairWeightedMass d X / (X : ℝ)) =
        (fun X : ℕ => affinePrimePatternMass S 1 X / (X : ℝ) +
          affinePrimePowerContamination S 1 X / (X : ℝ)) := by
      funext X
      rw [← add_div, ← affineTailWeightedMass_decomposition]
      change pairWeightedMass d X / (X : ℝ) =
        (pairPattern d).weightedCorrelation X / (X : ℝ)
      rw [pair_weightedCorrelation_eq d X hd]
    unfold LiteralPairLaw
    rw [heq]
    simpa only [add_zero] using hPrime.add hc

/-- Each positive even gap has actual cofinal prime pairs if its literal law holds. -/
theorem LITERAL_PAIR_LAW_TO_COFINAL_PRIMES
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) (h : LiteralPairLaw d) :
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ pairPrimeAt d n := by
  change Tendsto (fun X : ℕ => pairWeightedMass d X / (X : ℝ))
    atTop (𝓝 (pairSingularConstant d)) at h
  let S := (pairPattern d).toAffineSystem
  have hEligible : S.Eligible := pair_eligible_even d he
  have hPos : 0 < S.singularSeries :=
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hEligible).2
  have hCorr : Tendsto (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 S.singularSeries) := by
    change Tendsto (fun X : ℕ => (pairPattern d).weightedCorrelation X / (X : ℝ))
      atTop (𝓝 (pairSingularConstant d))
    simpa only [pair_weightedCorrelation_eq d _ hd] using h
  intro R
  obtain ⟨n, hn, hp⟩ := POSITIVE_CORRELATION_TO_COFINAL_PATTERN
    S hEligible.2.1 hPos hCorr R
  exact ⟨n, hn, (pair_primePattern_iff d n).mp hp⟩

theorem LITERAL_TWIN_PAIR_LAW_TO_TPC (h : LiteralPairLaw 2) :
    AttackOnTPC.TwinPrimeConjecture :=
  LITERAL_PAIR_LAW_TO_COFINAL_PRIMES 2 (by decide) (by decide) h

/-- Actual normalized finite Gram entry (untruncated second translate). -/
def pairGramEntry (X i j : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 X,
    ArithmeticFunction.vonMangoldt (n+i) *
      ArithmeticFunction.vonMangoldt (n+j)) / (X : ℝ)

theorem pairGramEntry_zero_eq (X d : ℕ) :
    pairGramEntry X 0 d = pairWeightedMass d X / (X : ℝ) := by
  simp [pairGramEntry, pairWeightedMass, pairWeight]

/-- Only the positive even-gap entries are encoded, not the full affine sector. -/
def evenPairTraceData : GPTraceMomentData where
  traceMoment := fun s X m =>
    match s with
    | .affineCorrelation => pairGramEntry X 0 (2*(m+1))
    | _ => 0
  targetTraceMoment := fun s m =>
    match s with
    | .affineCorrelation => pairSingularConstant (2*(m+1))
    | _ => 0

def EvenPairGP : Prop :=
  GPTraceMomentAt evenPairTraceData .affineCorrelation

theorem LITERAL_PAIR_GP_IFF_ALL_EVEN_PAIR_LAWS :
    EvenPairGP ↔ LiteralAllEvenPairLaws := by
  constructor
  · intro h d hd he
    obtain ⟨q, hq⟩ := he
    have hqpos : 0 < q := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, q = m+1 := ⟨q-1, by omega⟩
    have hd' : d = 2*(m+1) := by rw [hq, hm]
    rw [hd']
    have ht := h m
    simpa only [evenPairTraceData, pairGramEntry_zero_eq, LiteralPairLaw] using ht
  · intro h m
    have ht := h (2*(m+1)) (by omega) ⟨m+1, rfl⟩
    simpa only [evenPairTraceData, pairGramEntry_zero_eq, LiteralPairLaw] using ht

theorem LITERAL_PAIR_GP_TO_TPC (h : EvenPairGP) :
    AttackOnTPC.TwinPrimeConjecture :=
  LITERAL_TWIN_PAIR_LAW_TO_TPC
    ((LITERAL_PAIR_GP_IFF_ALL_EVEN_PAIR_LAWS.mp h) 2 (by decide) (by decide))

theorem FULL_AFFINE_GP_TO_LITERAL_PAIR_GP
    (h : GPTraceMomentAt affineCorrelationTraceData .affineCorrelation) :
    EvenPairGP :=
  LITERAL_PAIR_GP_IFF_ALL_EVEN_PAIR_LAWS.mpr
    (LITERAL_ALL_EVEN_PAIR_LAWS_IFF_PAIR_SECTOR.mpr
      (FIXED_SHIFT_TO_PRIME_PAIR_SECTOR
        (AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT
          (AFFINE_HARDY_LITTLEWOOD_IFF_LITERAL_GP.mpr h))))

end MasterPackage.LiteralPairGramV35

#print axioms MasterPackage.LiteralPairGramV35.LITERAL_PAIR_WEIGHTED_IFF_PRIME_LOG_LAW
#print axioms MasterPackage.LiteralPairGramV35.LITERAL_PAIR_LAW_TO_COFINAL_PRIMES
#print axioms MasterPackage.LiteralPairGramV35.LITERAL_PAIR_GP_IFF_ALL_EVEN_PAIR_LAWS
#print axioms MasterPackage.LiteralPairGramV35.LITERAL_PAIR_GP_TO_TPC
#print axioms MasterPackage.LiteralPairGramV35.FULL_AFFINE_GP_TO_LITERAL_PAIR_GP
