import MasterPackage.MixedPatternAsymptotic_uncompiled
import MasterPackage.ExactPrimeWordEdges_uncompiled
import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.ExactPrimeWordAsymptotic

open ChallengerDefinitions ArithmeticSpecialisations AffineCorrelationSectorGPRib
open AffineSingularSeriesConvergenceV34
open ExactPrimeWordEdges MixedPatternAsymptotic

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.
The exact prime word (including the excluded intermediate primes) inherits
the full leading weighted Hardy–Littlewood constant for the desired
admissible shift pattern. In particular this gives the weighted
consecutive-gap asymptotic for every fixed positive even gap.
It is conditional on ALL eligible affine normalized correlations, not
just the corresponding two-point correlation or RH.
-/

def excludedWordSet (H : ShiftPattern) (D : ℕ) : Finset AffineForm :=
  ((Finset.range (D+1)).filter (fun h => h ∉ H.shifts)).image shiftForm

theorem excludedWordSet_distinct (H : ShiftPattern) (D : ℕ) :
    ∀ K ∈ excludedWordSet H D, K ∉ H.toAffineSystem.forms := by
  intro K hK hIn
  obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hK
  have hn := (Finset.mem_filter.mp hh).2
  change shiftForm h ∈ H.shifts.image (fun a => (⟨1,a⟩ : AffineForm)) at hIn
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hIn
  have he' : a = h := by
    simpa [shiftForm] using congrArg AffineForm.intercept he
  apply hn
  simpa only [he'] using ha

theorem excludedWordSet_positive (H : ShiftPattern) (D : ℕ) :
    ∀ K ∈ excludedWordSet H D, 0 < K.slope := by
  intro K hK
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hK
  norm_num [shiftForm]

def WordSupported (H : ShiftPattern) (D : ℕ) : Prop :=
  ∀ h ∈ H.shifts, h ≤ D

theorem mixed_pattern_iff_exact_word
    (H : ShiftPattern) (D n : ℕ) (hs : WordSupported H D) :
    (H.toAffineSystem.PrimePatternAt n ∧
      ∀ K ∈ excludedWordSet H D, ¬ (K.eval n).Prime) ↔
      ExactPrimeWordAt H D n := by
  constructor
  · rintro ⟨hp,hn⟩ h hh
    constructor
    · intro hPrime
      by_contra hNot
      have hMem : shiftForm h ∈ excludedWordSet H D :=
        Finset.mem_image.mpr ⟨h,Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),hNot⟩,rfl⟩
      exact hn _ hMem (by simpa only [shiftForm_eval] using hPrime)
    · intro hIn
      simpa only [shiftForm_eval] using hp (shiftForm h) (shiftForm_mem H h hIn)
  · intro hw
    refine ⟨?_,?_⟩
    · intro L hL
      change L ∈ H.shifts.image (fun a => (⟨1,a⟩ : AffineForm)) at hL
      obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hL
      simpa [AffineForm.eval] using (hw h (hs h hh)).mpr hh
    · intro K hK hp
      obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hK
      have hmem := Finset.mem_filter.mp hh
      have hle : h ≤ D := by
        have := Finset.mem_range.mp hmem.1
        omega
      exact hmem.2 ((hw h hle).mp (by simpa only [shiftForm_eval] using hp))

/-- Weight is only the product for the desired shifts; excluded shifts
do not appear in the logarithmic product. -/
def exactWordWeightedMass (H : ShiftPattern) (D X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X,
    if ExactPrimeWordAt H D n then H.toAffineSystem.mangoldtProduct n else 0

theorem exactWordWeightedMass_eq_mixedMass
    (H : ShiftPattern) (D X : ℕ) (hs : WordSupported H D) :
    exactWordWeightedMass H D X =
      mixedPrimeMass H.toAffineSystem (excludedWordSet H D) 1 X := by
  unfold exactWordWeightedMass mixedPrimeMass mixedPrimeTerm
  apply Finset.sum_congr rfl
  intro n _
  rw [mixed_pattern_iff_exact_word H D n hs]

theorem EXACT_PRIME_WORD_WEIGHTED_ASYMPTOTIC
    (hCorr : AffineNormalizedCorrelationSector)
    (H : ShiftPattern) (D : ℕ) (hne : H.Nonempty)
    (ha : H.Admissible) (hs : WordSupported H D) :
    Tendsto (fun X : ℕ => exactWordWeightedMass H D X / (X : ℝ))
      atTop (𝓝 H.singularSeries) := by
  have he := shiftPattern_eligible H hne ha
  have h := MIXED_PRIME_MASS_NORMALIZED_LIMIT hCorr H.toAffineSystem he
    (excludedWordSet H D) (excludedWordSet_distinct H D)
    (excludedWordSet_positive H D)
  have hEq : (fun X : ℕ => exactWordWeightedMass H D X / (X : ℝ)) =
      (fun X : ℕ => mixedPrimeMass H.toAffineSystem (excludedWordSet H D) 1 X /
        (X : ℝ)) := by
    funext X
    rw [exactWordWeightedMass_eq_mixedMass H D X hs]
  rw [hEq]
  exact h

/-- Gap d is consecutive precisely when the prime word on [0,d]
has exactly the two endpoints prime. -/
theorem consecutive_iff_pair_word (d n : ℕ) (hd : 0 < d) :
    ConsecutivePrimePairAt n d ↔ ExactPrimeWordAt (pairPattern d) d n := by
  constructor
  · rintro ⟨hn,hnd,hNo⟩ j hj
    constructor
    · intro hp
      by_cases h0 : j = 0
      · simp [pairPattern,h0]
      · by_cases hEnd : j = d
        · simp [pairPattern,hEnd]
        · exact False.elim (hNo j (by omega) (by omega) hp)
    · intro hm
      have hh : j = 0 ∨ j = d := by simpa [pairPattern] using hm
      rcases hh with rfl | rfl
      · simpa using hn
      · exact hnd
  · intro h
    refine ⟨?_,?_,?_⟩
    · simpa using (h 0 (Nat.zero_le _)).mpr (by simp [pairPattern])
    · exact (h d le_rfl).mpr (by simp [pairPattern])
    · intro j hj hjd hp
      have hm := (h j hjd.le).mp hp
      have hh : j = 0 ∨ j = d := by simpa [pairPattern] using hm
      omega

def consecutiveGapLogMass (d X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X,
    if ConsecutivePrimePairAt n d then
      Real.log (n : ℝ) * Real.log (n+d : ℕ) else 0

theorem consecutiveGapLogMass_eq_wordMass (d X : ℕ) (hd : 0 < d) :
    consecutiveGapLogMass d X = exactWordWeightedMass (pairPattern d) d X := by
  unfold consecutiveGapLogMass exactWordWeightedMass
  apply Finset.sum_congr rfl
  intro n _
  rw [← consecutive_iff_pair_word d n hd]
  split_ifs with h
  · have he : (pairPattern d).toAffineSystem.forms =
        ({⟨1,0⟩,⟨1,d⟩} : Finset AffineForm) := by
      ext L
      simp only [ShiftPattern.toAffineSystem,pairPattern,Finset.mem_image,
        Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨a,rfl | rfl,rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0,Or.inl rfl,rfl⟩
        · exact ⟨d,Or.inr rfl,rfl⟩
    have hne : (⟨1,0⟩ : AffineForm) ≠ ⟨1,d⟩ := by
      intro hh
      have h' := congrArg AffineForm.intercept hh
      simp at h'
      omega
    unfold FiniteAffineSystem.mangoldtProduct
    rw [he,Finset.prod_insert (by simpa using hne),Finset.prod_singleton]
    simp only [AffineForm.eval,one_mul,add_zero]
    rw [ArithmeticFunction.vonMangoldt_apply_prime h.1,
      ArithmeticFunction.vonMangoldt_apply_prime h.2.1]
  · rfl

/-- Weighted asymptotic for true consecutive gaps, not just prime pairs.
The singular constant is the ordinary fixed-pair constant. -/
theorem CONSECUTIVE_GAP_WEIGHTED_ASYMPTOTIC
    (hCorr : AffineNormalizedCorrelationSector) (d : ℕ)
    (hd : 0 < d) (he : 2 ∣ d) :
    Tendsto (fun X : ℕ => consecutiveGapLogMass d X / (X : ℝ))
      atTop (𝓝 (pairPattern d).singularSeries) := by
  have hne : (pairPattern d).Nonempty := by simp [pairPattern,ShiftPattern.Nonempty]
  have hs : WordSupported (pairPattern d) d := by
    intro h hh
    have hm : h = 0 ∨ h = d := by simpa [pairPattern] using hh
    omega
  have h := EXACT_PRIME_WORD_WEIGHTED_ASYMPTOTIC hCorr
    (pairPattern d) d hne (even_pair_admissible d he) hs
  simpa only [consecutiveGapLogMass_eq_wordMass d _ hd] using h

/-- Native V34 removes a separate positivity assumption for the limit. -/
theorem CONSECUTIVE_GAP_POSITIVE_WEIGHTED_ASYMPTOTIC
    (hCorr : AffineNormalizedCorrelationSector) (d : ℕ)
    (hd : 0 < d) (he : 2 ∣ d) :
    0 < (pairPattern d).singularSeries ∧
      Tendsto (fun X : ℕ => consecutiveGapLogMass d X / (X : ℝ))
        atTop (𝓝 (pairPattern d).singularSeries) := by
  have hne : (pairPattern d).Nonempty := by simp [pairPattern,ShiftPattern.Nonempty]
  exact ⟨(ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE _
    (shiftPattern_eligible _ hne (even_pair_admissible d he))).2,
    CONSECUTIVE_GAP_WEIGHTED_ASYMPTOTIC hCorr d hd he⟩

#print axioms EXACT_PRIME_WORD_WEIGHTED_ASYMPTOTIC
#print axioms consecutive_iff_pair_word
#print axioms CONSECUTIVE_GAP_WEIGHTED_ASYMPTOTIC
#print axioms CONSECUTIVE_GAP_POSITIVE_WEIGHTED_ASYMPTOTIC

end MasterPackage.ExactPrimeWordAsymptotic
