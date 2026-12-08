import MasterPackage.ShiftExtensionSingularRatio_uncompiled
import MasterPackage.AffineMixedCountAsymptotics_uncompiled
import MasterPackage.LiteralPairGramV35_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.FinitePairTripleGapTransfer

open ChallengerDefinitions ArithmeticSpecialisations
open FiniteLocalObstruction AffineLocalDichotomy
open AffinePrimePowerNativeBoundV32 AffinePrimePowerStrippingV31
open MixedPatternAsymptotic ExactPrimeWordEdges
open AffineMixedCountAsymptotics LogWeightRemoval LiteralPairGramV35
open ShiftExtensionSingularRatio

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.
Exact finite counting inequalities for actual consecutive gaps, using
only pair and enlarged triple masses. Inadmissible primitive triples
have no prime hit past 3. No higher-order correlation or infinite-limit
exchange is required by this finite receiver.
-/

def pairSystem (d : ℕ) : FiniteAffineSystem := (pairPattern d).toAffineSystem

def tripleSystem (d j : ℕ) : FiniteAffineSystem :=
  insertForm (pairSystem d) (shiftForm j)

def intervalPairCount (d R X : ℕ) : ℕ := supportCount (pairPrimeAt d) R X

def intervalTripleCount (d j R X : ℕ) : ℕ :=
  supportCount (tripleSystem d j).PrimePatternAt R X

theorem pairSystem_unit (d : ℕ) : UnitShiftBound (pairSystem d) d := by
  intro L hL
  change L ∈ (pairPattern d).toAffineSystem.forms at hL
  rw [pair_forms] at hL
  simp only [Finset.mem_insert,Finset.mem_singleton] at hL
  rcases hL with rfl | rfl <;> simp

theorem intermediateForm_not_mem (d j : ℕ) (hj : 0 < j) (hjd : j < d) :
    shiftForm j ∉ (pairSystem d).forms := by
  change shiftForm j ∉ (pairPattern d).toAffineSystem.forms
  rw [pair_forms]
  simp [shiftForm,show j ≠ 0 by omega,show j ≠ d by omega]

theorem tripleSystem_unit (d j : ℕ) (hj : j ≤ d) :
    UnitShiftBound (tripleSystem d j) d := by
  intro L hL
  change L ∈ insert (shiftForm j) (pairSystem d).forms at hL
  rcases Finset.mem_insert.mp hL with rfl | hL
  · exact ⟨rfl,hj⟩
  · exact pairSystem_unit d L hL

theorem pairSystem_card (d : ℕ) (hd : 0 < d) :
    (pairSystem d).forms.card = 2 := by
  change (pairPattern d).toAffineSystem.forms.card = 2
  rw [shift_system_card,pairPattern_card d hd]

theorem tripleSystem_card (d j : ℕ) (hj : 0 < j) (hjd : j < d) :
    (tripleSystem d j).forms.card = 3 := by
  change (insert (shiftForm j) (pairSystem d).forms).card = 3
  rw [Finset.card_insert_of_notMem (intermediateForm_not_mem d j hj hjd),
    pairSystem_card d (by omega)]

theorem tripleSystem_positive (d j : ℕ) (hj : j ≤ d) :
    (tripleSystem d j).PositiveSlopes := by
  intro L hL
  have := (tripleSystem_unit d j hj L hL).1
  omega

theorem tripleSystem_nonempty (d j : ℕ) :
    (tripleSystem d j).Nonempty :=
  insertForm_nonempty _ _

theorem triple_pattern_iff (d j n : ℕ) :
    (tripleSystem d j).PrimePatternAt n ↔ pairPrimeAt d n ∧ (n+j).Prime := by
  unfold tripleSystem
  rw [insertForm_pattern_iff]
  change ((pairPattern d).toAffineSystem.PrimePatternAt n ∧
    Nat.Prime ((shiftForm j).eval n)) ↔ _
  rw [pair_primePattern_iff,shiftForm_eval]

/-- For unit-slope primitive systems only primes up to the number of forms
can obstruct admissibility. The obstruction bounds every simultaneous hit. -/
theorem primitive_inadmissible_hit_le_card
    (S : FiniteAffineSystem) (hPrim : PrimitiveForms S) (hSl : S.PositiveSlopes)
    (hBad : ¬ S.Admissible) (n : ℕ) (hHit : S.PrimePatternAt n) :
    n ≤ S.forms.card := by
  have hSmall : ¬ SmallPrimeAdmissibility S := by
    intro h
    exact hBad ((ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).mpr ⟨hPrim,h⟩)
  unfold SmallPrimeAdmissibility at hSmall
  push_neg at hSmall
  obtain ⟨p,hp,hpc,hCover⟩ := hSmall
  exact (PRIME_PATTERN_LE_COVERING_PRIME S hSl p n ⟨hp,hCover⟩ hHit).trans hpc

theorem INADMISSIBLE_TRIPLE_NO_LATE_HIT
    (d j : ℕ) (hj : 0 < j) (hjd : j < d)
    (hBad : ¬ (tripleSystem d j).Admissible) (n : ℕ) (hn : 3 < n) :
    ¬ (tripleSystem d j).PrimePatternAt n := by
  intro hp
  have hPrim : PrimitiveForms (tripleSystem d j) := by
    intro L hL
    rw [(tripleSystem_unit d j hjd.le L hL).1]
    simp
  have h := primitive_inadmissible_hit_le_card _ hPrim
    (tripleSystem_positive d j hjd.le) hBad n hp
  rw [tripleSystem_card d j hj hjd] at h
  omega

theorem TRIPLE_SINGULAR_SERIES_RELATIVE_BOUND
    (d j : ℕ) (he : 2 ∣ d) (hj : 0 < j) (hjd : j < d)
    (hT : (tripleSystem d j).Eligible) :
    (tripleSystem d j).singularSeries ≤ (d : ℝ)*(pairSystem d).singularSeries :=
  SHIFT_EXTENSION_SINGULAR_RATIO_LE_SPAN (pairSystem d) (shiftForm j) d
    (by omega) (pairSystem_unit d) rfl hjd.le
    (intermediateForm_not_mem d j hj hjd) (pair_eligible_even d he) hT

theorem supportCount_mono_predicate (P Q : ℕ → Prop) (R X : ℕ)
    (h : ∀ n, P n → Q n) : supportCount P R X ≤ supportCount Q R X := by
  classical
  unfold supportCount
  apply Finset.card_le_card
  intro n hn
  have hh := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hh.1,h n hh.2⟩

/-- Every nonconsecutive pair has a witness in the finite set of
intermediate offsets. A union bound counts it at most once per witness. -/
theorem pairCount_le_gapCount_add_triples (d A X : ℕ) (hAX : A ≤ X) :
    (intervalPairCount d 1 X : ℝ) ≤
      (consecutiveGapCount d X : ℝ) + (A : ℝ) +
        ∑ j ∈ Finset.Ioo 0 d, (intervalTripleCount d j (A+1) X : ℝ) := by
  classical
  have hTail :
      (intervalPairCount d (A+1) X : ℝ) ≤
      (supportCount (fun n => ConsecutivePrimePairAt n d) (A+1) X : ℝ) +
        ∑ j ∈ Finset.Ioo 0 d, (intervalTripleCount d j (A+1) X : ℝ) := by
    simp only [intervalPairCount,intervalTripleCount,supportCount_cast_eq_sum]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hp : pairPrimeAt d n
    · by_cases hg : ConsecutivePrimePairAt n d
      · simp only [if_pos hp,if_pos hg]
        have hnon : 0 ≤ ∑ j ∈ Finset.Ioo 0 d,
            if (tripleSystem d j).PrimePatternAt n then (1 : ℝ) else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        linarith
      · have hw : ∃ j : ℕ, 0 < j ∧ j < d ∧ (n+j).Prime := by
          by_contra hNo
          apply hg
          refine ⟨hp.1,hp.2,?_⟩
          intro j hj hjd hjp
          exact hNo ⟨j,hj,hjd,hjp⟩
        obtain ⟨j,hj,hjd,hjp⟩ := hw
        have ht := (triple_pattern_iff d j n).mpr ⟨hp,hjp⟩
        have hh := Finset.single_le_sum (f := fun j =>
          if (tripleSystem d j).PrimePatternAt n then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_Ioo.mpr ⟨hj,hjd⟩)
        rw [if_pos ht] at hh
        simpa [hp,hg] using hh
    · rw [if_neg hp]
      apply add_nonneg
      · split_ifs <;> norm_num
      · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hSplit := supportCount_split (pairPrimeAt d) A X hAX
  have hHead : (intervalPairCount d 1 A : ℝ) ≤ (A : ℝ) := by
    exact_mod_cast supportCount_prefix_le (pairPrimeAt d) A
  have hGapTail : (supportCount (fun n => ConsecutivePrimePairAt n d) (A+1) X : ℝ)
      ≤ (consecutiveGapCount d X : ℝ) := by
    have h := supportCount_split (fun n => ConsecutivePrimePairAt n d) A X hAX
    have hn : 0 ≤ (supportCount (fun n => ConsecutivePrimePairAt n d) 1 A : ℝ) := by positivity
    unfold consecutiveGapCount
    linarith
  change (intervalPairCount d 1 X : ℝ) =
    (intervalPairCount d 1 A : ℝ)+(intervalPairCount d (A+1) X : ℝ) at hSplit
  linarith

theorem consecutive_count_le_pair (d X : ℕ) :
    consecutiveGapCount d X ≤ intervalPairCount d 1 X :=
  supportCount_mono_predicate _ _ 1 X (fun _ h => ⟨h.1,h.2.1⟩)

theorem primeMass_eq_supportMass (S : FiniteAffineSystem) (R X : ℕ) :
    affinePrimePatternMass S R X = supportMass S.PrimePatternAt S.mangoldtProduct R X := rfl

theorem primeMass_le_raw_prefix (S : FiniteAffineSystem) (X : ℕ) :
    affinePrimePatternMass S 1 X ≤ S.weightedCorrelation X := by
  have h := affineTailWeightedMass_decomposition S 1 X
  change S.weightedCorrelation X = affinePrimePatternMass S 1 X +
    affinePrimePowerContamination S 1 X at h
  linarith [affinePrimePowerContamination_nonneg S 1 X]

theorem affinePrimeMass_mono_interval (S : FiniteAffineSystem)
    (A X : ℕ) :
    affinePrimePatternMass S (A+1) X ≤ affinePrimePatternMass S 1 X := by
  classical
  unfold affinePrimePatternMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc (by omega) le_rfl
  · intro n _ _
    split_ifs
    · exact mangoldtProduct_nonneg S n
    · exact le_rfl

/-- A common lower log bound on the late triple support turns a raw
triple upper estimate into a count upper estimate. Ineligible triples
cost exactly zero after A >= 3. -/
theorem tripleCount_le_raw_budget
    (d j A X : ℕ) (hj : 0 < j) (hjd : j < d) (hA : 3 ≤ A)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (hLog : ∀ n ∈ Finset.Icc (A+1) X, T ≤ Real.log (n : ℝ))
    (hRaw : (tripleSystem d j).Eligible → (tripleSystem d j).weightedCorrelation X ≤ M) :
    (intervalTripleCount d j (A+1) X : ℝ) ≤ M/T^3 := by
  let S := tripleSystem d j
  by_cases he : S.Eligible
  · have hcard : S.forms.card = 3 := tripleSystem_card d j hj hjd
    have hWeight : ∀ n ∈ Finset.Icc (A+1) X, S.PrimePatternAt n →
        T^3 ≤ S.mangoldtProduct n := by
      intro n hn hp
      rw [← hcard]
      unfold FiniteAffineSystem.mangoldtProduct
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro L _
        exact hT.le
      · intro L hL
        have hUnit := tripleSystem_unit d j hjd.le L hL
        have hPr := hp L hL
        rw [ArithmeticFunction.vonMangoldt_apply_prime hPr]
        have hnv : n ≤ L.eval n :=
          affine_eval_ge_start L (by omega) n
        have hn0 : 0 < (n : ℝ) := by
          exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
        exact (hLog n hn).trans (Real.log_le_log hn0 (by exact_mod_cast hnv))
    have hh := count_mul_le_supportMass S.PrimePatternAt S.mangoldtProduct
      (A+1) X (T^3) hWeight
    change (intervalTripleCount d j (A+1) X : ℝ)*T^3 ≤
      affinePrimePatternMass S (A+1) X at hh
    exact (le_div_iff₀ (pow_pos hT _)).mpr
      (hh.trans ((affinePrimeMass_mono_interval S A X).trans
        ((primeMass_le_raw_prefix S X).trans (hRaw he))))
  · have ha : ¬ S.Admissible := fun h =>
      he ⟨tripleSystem_nonempty d j,tripleSystem_positive d j hjd.le,h⟩
    have hz : intervalTripleCount d j (A+1) X = 0 := by
      classical
      unfold intervalTripleCount supportCount
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hh := Finset.mem_filter.mp hn
      exact INADMISSIBLE_TRIPLE_NO_LATE_HIT d j hj hjd ha n
        (by have := (Finset.mem_Icc.mp hh.1).1; omega) hh.2
    rw [hz,Nat.cast_zero]
    exact div_nonneg hM (pow_nonneg hT.le _)

/-- Finite two-sided receiver. P is the literal pair-only weighted mass.
M bounds raw eligible triple masses; no conjecture for inadmissible
triples is required. U and T bound the pair log factors from above
and the late affine log factors from below. -/
theorem FINITE_CONSECUTIVE_GAP_COUNT_SANDWICH
    (d A X : ℕ) (hd : 0 < d) (hA : 3 ≤ A) (hAX : A ≤ X)
    (T U M : ℝ) (hT : 0 < T) (hU : 0 < U) (hM : 0 ≤ M)
    (hLog : ∀ n ∈ Finset.Icc (A+1) X, T ≤ Real.log (n : ℝ))
    (hUpper : ∀ n ∈ Finset.Icc 1 X, pairPrimeAt d n →
      Real.log (n : ℝ)*Real.log (n+d : ℕ) ≤ U^2)
    (hRaw : ∀ j : ℕ, 0 < j → j < d → (tripleSystem d j).Eligible →
      (tripleSystem d j).weightedCorrelation X ≤ M) :
    affinePrimePatternMass (pairSystem d) 1 X/U^2 - (A : ℝ) -
        (d : ℝ)*(M/T^3) ≤ (consecutiveGapCount d X : ℝ) ∧
      (consecutiveGapCount d X : ℝ) ≤
        (A : ℝ)+affinePrimePatternMass (pairSystem d) 1 X/T^2 := by
  let w : ℕ → ℝ := fun n => Real.log (n : ℝ)*Real.log (n+d : ℕ)
  have hMass : supportMass (pairPrimeAt d) w 1 X =
      affinePrimePatternMass (pairSystem d) 1 X := by
    change pairPrimeLogMass d X = _
    exact (pair_primePatternMass_eq d X hd).symm
  have hPairLo := supportMass_le_count_mul (pairPrimeAt d) w 1 X (U^2) hUpper
  rw [hMass] at hPairLo
  change affinePrimePatternMass (pairSystem d) 1 X ≤
      (intervalPairCount d 1 X : ℝ)*U^2 at hPairLo
  have hLo := (div_le_iff₀ (pow_pos hU 2)).mpr hPairLo
  have hTriple : (∑ j ∈ Finset.Ioo 0 d,
      (intervalTripleCount d j (A+1) X : ℝ)) ≤ (d : ℝ)*(M/T^3) := by
    calc
      _ ≤ ∑ _j ∈ Finset.Ioo 0 d, M/T^3 := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := Finset.mem_Ioo.mp hj
        exact tripleCount_le_raw_budget d j A X hh.1 hh.2 hA
          T M hT hM hLog (hRaw j hh.1 hh.2)
      _ = ((Finset.Ioo 0 d).card : ℝ)*(M/T^3) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hM (pow_nonneg hT.le _))
        exact_mod_cast (show (Finset.Ioo 0 d).card ≤ d from
          (Finset.card_le_card (show Finset.Ioo 0 d ⊆ Finset.range d from
            fun n hn => Finset.mem_range.mpr (Finset.mem_Ioo.mp hn).2)).trans_eq
            (Finset.card_range d))
  have hUnion := pairCount_le_gapCount_add_triples d A X hAX
  constructor
  · linarith
  · have hPairTail := count_mul_le_supportMass (pairPrimeAt d) w
      (A+1) X (T^2) (by
        intro n hn hp
        have hn0 : 0 < (n : ℝ) := by
          exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
        have hL := hLog n hn
        have hR := hL.trans (Real.log_le_log hn0
          (by exact_mod_cast (show n ≤ n+d by omega)))
        dsimp [w]
        rw [pow_two]
        exact mul_le_mul hL hR hT.le (hT.le.trans hL))
    have hSplit := supportMass_split (pairPrimeAt d) w A X hAX
    have hHead : 0 ≤ supportMass (pairPrimeAt d) w 1 A := by
      apply supportMass_nonneg
      intro n hp
      exact mul_nonneg hp.1.log_pos.le hp.2.log_pos.le
    have hTail : supportMass (pairPrimeAt d) w (A+1) X ≤
        affinePrimePatternMass (pairSystem d) 1 X := by
      rw [← hMass]
      linarith
    have hC : (intervalPairCount d (A+1) X : ℝ) ≤
        affinePrimePatternMass (pairSystem d) 1 X/T^2 :=
      (le_div_iff₀ (pow_pos hT _)).mpr (hPairTail.trans hTail)
    have hHeadCount : (intervalPairCount d 1 A : ℝ) ≤ A := by
      exact_mod_cast supportCount_prefix_le (pairPrimeAt d) A
    have hCounts := supportCount_split (pairPrimeAt d) A X hAX
    change (intervalPairCount d 1 X : ℝ) =
      (intervalPairCount d 1 A : ℝ)+(intervalPairCount d (A+1) X : ℝ) at hCounts
    have hG : (consecutiveGapCount d X : ℝ) ≤ intervalPairCount d 1 X := by
      exact_mod_cast consecutive_count_le_pair d X
    linarith

#print axioms INADMISSIBLE_TRIPLE_NO_LATE_HIT
#print axioms TRIPLE_SINGULAR_SERIES_RELATIVE_BOUND
#print axioms FINITE_CONSECUTIVE_GAP_COUNT_SANDWICH

end MasterPackage.FinitePairTripleGapTransfer
