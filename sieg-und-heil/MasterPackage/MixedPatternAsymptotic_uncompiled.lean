import MasterPackage.AffineRelativeWindowEdges_uncompiled
import MasterPackage.AffineLocalDichotomy_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.MixedPatternAsymptotic

open ChallengerDefinitions ArithmeticSpecialisations
open AffineCorrelationSectorGPRib AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32 AffineLocalDichotomy
open AffineDyadicAbundance_uncompiled CofinalPositiveCorrelation

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.
Under all-eligible affine normalized correlation, imposing finitely many
additional composite exclusions does not alter the leading weighted
prime-pattern asymptotic. The exclusions must be positive-slope forms
distinct from every desired form. No proportionality restriction is needed:
an inadmissible enlarged system has only finitely many prime hits.
This is a fixed-system result, not uniform in moving patterns.
-/

def insertForm (S : FiniteAffineSystem) (K : AffineForm) :
    FiniteAffineSystem := ⟨insert K S.forms⟩

theorem insertForm_nonempty (S : FiniteAffineSystem) (K : AffineForm) :
    (insertForm S K).Nonempty := by
  simp [insertForm, FiniteAffineSystem.Nonempty]

theorem insertForm_positiveSlopes (S : FiniteAffineSystem) (K : AffineForm)
    (hS : S.PositiveSlopes) (hK : 0 < K.slope) :
    (insertForm S K).PositiveSlopes := by
  intro L hL
  change L ∈ insert K S.forms at hL
  rcases Finset.mem_insert.mp hL with rfl | hL
  · exact hK
  · exact hS L hL

theorem insertForm_pattern_iff (S : FiniteAffineSystem) (K : AffineForm)
    (n : ℕ) :
    (insertForm S K).PrimePatternAt n ↔
      S.PrimePatternAt n ∧ (K.eval n).Prime := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro L hL
      exact h L (Finset.mem_insert_of_mem hL)
    · exact h K (Finset.mem_insert_self _ _)
  · rintro ⟨hS,hK⟩ L hL
    change L ∈ insert K S.forms at hL
    rcases Finset.mem_insert.mp hL with rfl | hL
    · exact hK
    · exact hS L hL

theorem insertForm_weight (S : FiniteAffineSystem) (K : AffineForm)
    (hK : K ∉ S.forms) (n : ℕ) :
    (insertForm S K).mangoldtProduct n =
      ArithmeticFunction.vonMangoldt (K.eval n) * S.mangoldtProduct n := by
  unfold FiniteAffineSystem.mangoldtProduct insertForm
  rw [Finset.prod_insert hK]

/-- Every nonempty positive-slope system has eventually O(X) prime-only
mass, conditional on normalized correlation only for eligible systems.
In the inadmissible case no analytic hypothesis is needed. -/
theorem PRIME_ONLY_MASS_EVENTUALLY_LINEAR
    (hCorr : AffineNormalizedCorrelationSector)
    (S : FiniteAffineSystem) (hNonempty : S.Nonempty)
    (hSlopes : S.PositiveSlopes) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      affinePrimePatternMass S 1 X ≤ C * (X : ℝ) := by
  classical
  by_cases ha : S.Admissible
  · have he : S.Eligible := ⟨hNonempty,hSlopes,ha⟩
    have hl := primePatternMass_normalized_limit S hSlopes (hCorr S he)
    obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp hl) 1 (by norm_num)
    refine ⟨|S.singularSeries|+1, by positivity, max N 1, ?_⟩
    intro X hX
    have hx : 0 < (X : ℝ) := by
      exact_mod_cast (show 0 < X by
        have := (le_max_right N 1).trans hX
        omega)
    have hd := hN X ((le_max_left N 1).trans hX)
    rw [Real.dist_eq] at hd
    have hh := (abs_lt.mp hd).2
    have hu : affinePrimePatternMass S 1 X / (X : ℝ) ≤
        |S.singularSeries|+1 := by linarith [le_abs_self S.singularSeries]
    exact (div_le_iff₀ hx).mp hu
  · let A := obstructionBound S + 1
    let C := |affinePrimePatternMass S 1 A| + 1
    refine ⟨C, by dsimp [C]; positivity, max A 1, ?_⟩
    intro X hX
    have hAX : A ≤ X := (le_max_left A 1).trans hX
    have hNo : ∀ n : ℕ, A ≤ n → ¬ S.PrimePatternAt n := by
      intro n hn
      exact NO_PATTERN_ABOVE_OBSTRUCTION_BOUND S hSlopes ha n (by
        dsimp [A] at hn
        omega)
    rw [primePatternMass_constant_of_no_tail S A X hAX hNo]
    have hX1 : (1 : ℝ) ≤ X := by
      exact_mod_cast ((le_max_right A 1).trans hX)
    have hc : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ ≤ C := by dsimp [C]; linarith [le_abs_self (affinePrimePatternMass S 1 A)]
      _ = C * 1 := by ring
      _ ≤ C * (X : ℝ) := mul_le_mul_of_nonneg_left hX1 hc

def primeTerm (S : FiniteAffineSystem) (n : ℕ) : ℝ :=
  if S.PrimePatternAt n then S.mangoldtProduct n else 0

def singleLossTerm (S : FiniteAffineSystem) (K : AffineForm) (n : ℕ) : ℝ :=
  if S.PrimePatternAt n ∧ (K.eval n).Prime then S.mangoldtProduct n else 0

def singleLossMass (S : FiniteAffineSystem) (K : AffineForm) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, singleLossTerm S K n

theorem primeTerm_nonneg (S : FiniteAffineSystem) (n : ℕ) :
    0 ≤ primeTerm S n := by
  unfold primeTerm
  split_ifs
  · exact mangoldtProduct_nonneg S n
  · exact le_rfl

theorem singleLossTerm_nonneg (S : FiniteAffineSystem) (K : AffineForm)
    (n : ℕ) : 0 ≤ singleLossTerm S K n := by
  unfold singleLossTerm
  split_ifs
  · exact mangoldtProduct_nonneg S n
  · exact le_rfl

theorem singleLossTerm_le_primeTerm (S : FiniteAffineSystem) (K : AffineForm)
    (n : ℕ) : singleLossTerm S K n ≤ primeTerm S n := by
  unfold singleLossTerm primeTerm
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' h.1)
  · exact mangoldtProduct_nonneg S n
  · exact le_rfl

theorem primeTerm_insert_eq (S : FiniteAffineSystem) (K : AffineForm)
    (hK : K ∉ S.forms) (n : ℕ) :
    primeTerm (insertForm S K) n =
      Real.log (K.eval n : ℝ) * singleLossTerm S K n := by
  unfold primeTerm singleLossTerm
  rw [insertForm_pattern_iff]
  split_ifs with h
  · rw [insertForm_weight S K hK,
      ArithmeticFunction.vonMangoldt_apply_prime h.2]
  · simp

theorem primePatternMass_nonneg (S : FiniteAffineSystem) (R X : ℕ) :
    0 ≤ affinePrimePatternMass S R X := by
  change 0 ≤ ∑ n ∈ Finset.Icc R X, primeTerm S n
  exact Finset.sum_nonneg (fun n _ => primeTerm_nonneg S n)

/-- An explicit finite upper bound: the loss on (A,X] is charged to
the larger system, divided by a lower bound T for the extra log factor. -/
theorem SINGLE_EXCLUSION_LOSS_BOUND
    (S : FiniteAffineSystem) (K : AffineForm) (hK : K ∉ S.forms)
    (A X : ℕ) (hAX : A ≤ X) (T : ℝ) (hT : 0 < T)
    (hLog : ∀ n : ℕ, A < n → T ≤ Real.log (K.eval n : ℝ)) :
    singleLossMass S K X ≤ affinePrimePatternMass S 1 A +
      affinePrimePatternMass (insertForm S K) 1 X / T := by
  unfold singleLossMass
  rw [sum_Icc_one_split (singleLossTerm S K) A X hAX]
  have hPrefix :
      (∑ n ∈ Finset.Icc 1 A, singleLossTerm S K n) ≤
        affinePrimePatternMass S 1 A := by
    change _ ≤ ∑ n ∈ Finset.Icc 1 A, primeTerm S n
    exact Finset.sum_le_sum (fun n _ => singleLossTerm_le_primeTerm S K n)
  have hTail :
      T * (∑ n ∈ Finset.Icc (A+1) X, singleLossTerm S K n) ≤
        affinePrimePatternMass (insertForm S K) 1 X := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ n ∈ Finset.Icc (A+1) X, primeTerm (insertForm S K) n := by
        apply Finset.sum_le_sum
        intro n hn
        rw [primeTerm_insert_eq S K hK]
        have hnA := (Finset.mem_Icc.mp hn).1
        exact mul_le_mul_of_nonneg_right (hLog n (by omega))
          (singleLossTerm_nonneg S K n)
      _ ≤ _ := by
        change _ ≤ ∑ n ∈ Finset.Icc 1 X, primeTerm (insertForm S K) n
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc (by omega) le_rfl
        · intro n _ _
          exact primeTerm_nonneg _ n
  have hh : (∑ n ∈ Finset.Icc (A+1) X, singleLossTerm S K n) ≤
      affinePrimePatternMass (insertForm S K) 1 X / T :=
    (le_div_iff₀ hT).mpr (by simpa only [mul_comm] using hTail)
  linarith

/-- Single extra prime events contribute o(X) of the original weighted mass. -/
theorem SINGLE_EXCLUSION_NORMALIZED_LOSS_ZERO
    (hCorr : AffineNormalizedCorrelationSector)
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (K : AffineForm) (hK : K ∉ S.forms) (hSlope : 0 < K.slope) :
    Tendsto (fun X : ℕ => singleLossMass S K X / (X : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨C,hC,N,hN⟩ := PRIME_ONLY_MASS_EVENTUALLY_LINEAR hCorr
    (insertForm S K) (insertForm_nonempty S K)
    (insertForm_positiveSlopes S K hSlopes hSlope)
  apply Metric.tendsto_atTop.2
  intro ε hε
  let T : ℝ := 4*C/ε
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (Real.exp T)
  have hLog : ∀ n : ℕ, A < n → T ≤ Real.log (K.eval n : ℝ) := by
    intro n hn
    have hAn : (A : ℝ) ≤ (K.eval n : ℝ) := by
      exact_mod_cast (hn.le.trans (affine_eval_ge_start K hSlope n))
    have hlt : Real.exp T < (K.eval n : ℝ) := hA.trans_le hAn
    have hh := Real.log_lt_log (Real.exp_pos T) hlt
    rw [Real.log_exp] at hh
    exact hh.le
  let P := affinePrimePatternMass S 1 A
  obtain ⟨B,hB⟩ := exists_nat_gt (4*P/ε)
  refine ⟨max (max A N) (max B 1), ?_⟩
  intro X hX
  have hAX : A ≤ X := (le_max_left A N).trans ((le_max_left _ _).trans hX)
  have hNX : N ≤ X := (le_max_right A N).trans ((le_max_left _ _).trans hX)
  have hBX : B ≤ X := (le_max_left B 1).trans ((le_max_right _ _).trans hX)
  have hx : 0 < (X : ℝ) := by
    have h1 := (le_max_right B 1).trans ((le_max_right _ _).trans hX)
    exact_mod_cast (show 0 < X by omega)
  have hP : P / (X : ℝ) < ε/4 := by
    have hb' : 4*P/ε < (X : ℝ) :=
      hB.trans_le (by exact_mod_cast hBX)
    have hb'' := (div_lt_iff₀ hε).mp hb'
    apply (div_lt_iff₀ hx).mpr
    nlinarith only [hb'']
  have hL := SINGLE_EXCLUSION_LOSS_BOUND S K hK A X hAX T hT hLog
  have hUpper : affinePrimePatternMass (insertForm S K) 1 X / T ≤
      (C*(X : ℝ))/T :=
    div_le_div_of_nonneg_right (hN X hNX) hT.le
  have hCratio : C / T = ε/4 := by
    dsimp [T]
    field_simp [hC.ne',hε.ne'] <;> ring
  have hQ : singleLossMass S K X / (X : ℝ) ≤ P / (X : ℝ) + ε/4 := by
    have h := div_le_div_of_nonneg_right (hL.trans
      (add_le_add_left hUpper (affinePrimePatternMass S 1 A))) hx.le
    rw [add_div] at h
    have he : (C*(X : ℝ))/T/(X : ℝ) = ε/4 := by
      calc
        _ = C/T := by field_simp [hT.ne',hx.ne'] <;> ring
        _ = _ := hCratio
    rw [he] at h
    exact h
  have hn : 0 ≤ singleLossMass S K X / (X : ℝ) := by
    apply div_nonneg _ hx.le
    unfold singleLossMass
    exact Finset.sum_nonneg (fun n _ => singleLossTerm_nonneg S K n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  linarith

/-- Mixed words are measured with the ORIGINAL desired-form weights. -/
def mixedPrimeTerm (S : FiniteAffineSystem) (F : Finset AffineForm)
    (n : ℕ) : ℝ :=
  if S.PrimePatternAt n ∧ (∀ K ∈ F, ¬ (K.eval n).Prime)
    then S.mangoldtProduct n else 0

def mixedPrimeMass (S : FiniteAffineSystem) (F : Finset AffineForm)
    (R X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc R X, mixedPrimeTerm S F n

def totalLossTerm (S : FiniteAffineSystem) (F : Finset AffineForm)
    (n : ℕ) : ℝ := primeTerm S n - mixedPrimeTerm S F n

theorem totalLossTerm_bounds (S : FiniteAffineSystem) (F : Finset AffineForm)
    (n : ℕ) :
    0 ≤ totalLossTerm S F n ∧
      totalLossTerm S F n ≤ ∑ K ∈ F, singleLossTerm S K n := by
  classical
  by_cases hS : S.PrimePatternAt n
  · by_cases hF : ∀ K ∈ F, ¬ (K.eval n).Prime
    · have hzero : totalLossTerm S F n = 0 := by
        simp [totalLossTerm,primeTerm,mixedPrimeTerm,hS,hF]
      rw [hzero]
      exact ⟨le_rfl,Finset.sum_nonneg (fun K _ => singleLossTerm_nonneg S K n)⟩
    · push_neg at hF
      obtain ⟨K,hKF,hKP⟩ := hF
      have hbad : ¬ (∀ J ∈ F, ¬ (J.eval n).Prime) :=
        fun h => h K hKF hKP
      have he : totalLossTerm S F n = S.mangoldtProduct n := by
        simp [totalLossTerm,primeTerm,mixedPrimeTerm,hS,hbad]
      rw [he]
      refine ⟨mangoldtProduct_nonneg S n,?_⟩
      have h := Finset.single_le_sum (fun J _ => singleLossTerm_nonneg S J n) hKF
      simpa [singleLossTerm,hS,hKP] using h
  · have he : totalLossTerm S F n = 0 := by
      simp [totalLossTerm,primeTerm,mixedPrimeTerm,hS]
    rw [he]
    exact ⟨le_rfl,Finset.sum_nonneg (fun K _ => singleLossTerm_nonneg S K n)⟩

theorem totalLossMass_bounds (S : FiniteAffineSystem) (F : Finset AffineForm)
    (X : ℕ) :
    0 ≤ affinePrimePatternMass S 1 X - mixedPrimeMass S F 1 X ∧
      affinePrimePatternMass S 1 X - mixedPrimeMass S F 1 X ≤
        ∑ K ∈ F, singleLossMass S K X := by
  have he : affinePrimePatternMass S 1 X - mixedPrimeMass S F 1 X =
      ∑ n ∈ Finset.Icc 1 X, totalLossTerm S F n := by
    change (∑ n ∈ Finset.Icc 1 X, primeTerm S n) -
      (∑ n ∈ Finset.Icc 1 X, mixedPrimeTerm S F n) = _
    rw [← Finset.sum_sub_distrib]
    rfl
  have hnon : 0 ≤ affinePrimePatternMass S 1 X - mixedPrimeMass S F 1 X := by
    rw [he]
    exact Finset.sum_nonneg (fun n _ => (totalLossTerm_bounds S F n).1)
  refine ⟨hnon,?_⟩
  rw [he]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X, ∑ K ∈ F, singleLossTerm S K n :=
      Finset.sum_le_sum (fun n _ => (totalLossTerm_bounds S F n).2)
    _ = _ := by rw [Finset.sum_comm]; rfl

/-- Finitely many exclusions together still lose only o(X).
This uses finite sum continuity and the single-exclusion bound. -/
theorem FINITE_EXCLUSIONS_NORMALIZED_LOSS_ZERO
    (hCorr : AffineNormalizedCorrelationSector)
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (F : Finset AffineForm)
    (hDistinct : ∀ K ∈ F, K ∉ S.forms)
    (hSlope : ∀ K ∈ F, 0 < K.slope) :
    Tendsto (fun X : ℕ =>
      (affinePrimePatternMass S 1 X - mixedPrimeMass S F 1 X) / (X : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  have hsum : Tendsto (fun X : ℕ =>
      ∑ K ∈ F, singleLossMass S K X / (X : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have hh := tendsto_finset_sum F (fun K hK =>
      SINGLE_EXCLUSION_NORMALIZED_LOSS_ZERO hCorr S hSlopes K
        (hDistinct K hK) (hSlope K hK))
    simpa using hh
  apply tendsto_zero_of_nonneg_le _ _ hsum
  · intro X
    exact div_nonneg (totalLossMass_bounds S F X).1 (by positivity)
  · intro X
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (totalLossMass_bounds S F X).2 (by positivity)

/-- The leading singular-series constant of the desired weighted pattern
survives ALL finitely many extra composite exclusions. -/
theorem MIXED_PRIME_MASS_NORMALIZED_LIMIT
    (hCorr : AffineNormalizedCorrelationSector)
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (F : Finset AffineForm)
    (hDistinct : ∀ K ∈ F, K ∉ S.forms)
    (hSlope : ∀ K ∈ F, 0 < K.slope) :
    Tendsto (fun X : ℕ => mixedPrimeMass S F 1 X / (X : ℝ))
      atTop (𝓝 S.singularSeries) := by
  have hP := primePatternMass_normalized_limit S hS.2.1 (hCorr S hS)
  have hL := FINITE_EXCLUSIONS_NORMALIZED_LOSS_ZERO hCorr S hS.2.1
    F hDistinct hSlope
  have he : (fun X : ℕ => affinePrimePatternMass S 1 X / (X : ℝ) -
      (affinePrimePatternMass S 1 X - mixedPrimeMass S F 1 X) / (X : ℝ)) =
      (fun X : ℕ => mixedPrimeMass S F 1 X / (X : ℝ)) := by
    funext X
    rw [← sub_div]
    ring
  rw [← he]
  simpa only [sub_zero] using hP.sub hL

#print axioms PRIME_ONLY_MASS_EVENTUALLY_LINEAR
#print axioms SINGLE_EXCLUSION_LOSS_BOUND
#print axioms SINGLE_EXCLUSION_NORMALIZED_LOSS_ZERO
#print axioms FINITE_EXCLUSIONS_NORMALIZED_LOSS_ZERO
#print axioms MIXED_PRIME_MASS_NORMALIZED_LIMIT

end MasterPackage.MixedPatternAsymptotic
