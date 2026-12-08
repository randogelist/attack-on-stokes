import MasterPackage.IndependentStatisticalSharpEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentOneSidedTauberian

open LanglandsAssembly AHVRPNTSharpCutoff
open SectorIdentity SectorIdentityMinimal MomentBKQRRib
open IndependentNormalizedMasterClosure IndependentGlobalZeroDefectEdges
open IndependentDenseOnePointEdges IndependentGramMasterObstructions
open IndependentOnePointTauberian IndependentCesaroWindowEdges
open IndependentCesaroMasterEdges IndependentStatisticalSharpEdges
open OnePointSectorGPRib NativeCayleyMinimalAX

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
One-sided Tauberian upgrade for real signed statistics. Statistical
convergence supplies good observations on both sides of each large
cutoff. A lower bound on variation suffices to trap the value between
these observations; an upper variation estimate is unnecessary.
The actual arithmetic one-sided bound remains a separate obligation.
-/

def RelativeSlowDecrease (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℕ,
    ∀ A X : ℕ, R ≤ A → A ≤ X → (1-δ)*(X : ℝ) ≤ (A : ℝ) →
      f A - ε < f X

theorem STATISTICAL_LIMIT_TO_GOOD_BRACKETS
    (f : ℕ → ℝ) (b : ℝ) (h : StatisticalLimit f b) :
    TargetGoodBrackets f b := by
  intro ε hε δ hδ K
  let g := exceptionIndicator f b ε
  have hb : RelativeGoodBrackets g :=
    CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS g
      (exceptionIndicator_nonneg f b ε) (h ε hε)
  obtain ⟨R,hR⟩ := hb (1/2) (by norm_num) δ hδ K
  refine ⟨R, ?_⟩
  intro X hX
  obtain ⟨A,B,hK,ha,hax,hxb,hca,hcb,hga,hgb⟩ := hR X hX
  have hgood (n : ℕ) (hn : g n < 1/2) : |f n-b| < ε := by
    by_contra! hbad
    have hg : g n = 1 := by
      unfold g exceptionIndicator
      rw [if_pos (by simpa only [Real.dist_eq] using hbad)]
    rw [hg] at hn
    norm_num at hn
  exact ⟨A,B,hK,ha,hax,hxb,hca,hcb,hgood A hga,hgood B hgb⟩

theorem SLOW_DECREASE_LIMIT_OF_GOOD_BRACKETS
    (f : ℕ → ℝ) (b : ℝ) (ho : RelativeSlowDecrease f)
    (h : TargetGoodBrackets f b) :
    Tendsto f atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,K,hK⟩ := ho (ε/2) (by linarith)
  have he : 0 < ε/2 := by linarith
  obtain ⟨R,hR⟩ := h (ε/2) he δ hδ K
  refine ⟨R, ?_⟩
  intro X hX
  obtain ⟨A,B,hKA,ha,hax,hxb,hca,hcb,hea,heb⟩ := hR X hX
  have hl := hK A X hKA hax hca
  have hKX := hKA.trans hax
  have hX0 : 0 ≤ (X : ℝ) := by positivity
  have hbr : (1-δ)*(B : ℝ) ≤ (X : ℝ) := by
    by_cases hd : δ ≤ 1
    · have ht := mul_le_mul_of_nonneg_left hcb (sub_nonneg.mpr hd)
      nlinarith only [ht, mul_nonneg (sq_nonneg δ) hX0]
    · have hδ' : 1-δ ≤ 0 := by linarith
      exact (mul_nonpos_of_nonpos_of_nonneg hδ' (by positivity)).trans hX0
  have hu := hK X B hKX hxb hbr
  rw [Real.dist_eq]
  apply abs_lt.mpr
  have hA := (abs_lt.mp hea).1
  have hB := (abs_lt.mp heb).2
  constructor <;> linarith only [hA,hB,hl,hu]

theorem STATISTICAL_AND_SLOW_DECREASE_TO_LIMIT
    (f : ℕ → ℝ) (b : ℝ) (h : StatisticalLimit f b)
    (ho : RelativeSlowDecrease f) :
    Tendsto f atTop (𝓝 b) :=
  SLOW_DECREASE_LIMIT_OF_GOOD_BRACKETS f b ho
    (STATISTICAL_LIMIT_TO_GOOD_BRACKETS f b h)

theorem LIMIT_TO_STATISTICAL (f : ℕ → ℝ) (b : ℝ)
    (h : Tendsto f atTop (𝓝 b)) : StatisticalLimit f b := by
  intro ε hε
  apply FULL_ZERO_TO_CESARO_ZERO
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) ε hε
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
  filter_upwards [eventually_ge_atTop R] with r hr
  simp [exceptionIndicator, not_le_of_gt (hR r hr)]

theorem LIMIT_TO_RELATIVE_SLOW_DECREASE (f : ℕ → ℝ) (b : ℝ)
    (h : Tendsto f atTop (𝓝 b)) : RelativeSlowDecrease f := by
  intro ε hε
  obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp h) (ε/2) (by linarith)
  refine ⟨1,zero_lt_one,R, ?_⟩
  intro A X hRA hAX _
  have ha := hR A hRA
  have hx := hR X (hRA.trans hAX)
  rw [Real.dist_eq] at ha hx
  linarith only [(abs_lt.mp ha).2,(abs_lt.mp hx).1]

theorem LIMIT_IFF_STATISTICAL_AND_SLOW_DECREASE
    (f : ℕ → ℝ) (b : ℝ) :
    Tendsto f atTop (𝓝 b) ↔ StatisticalLimit f b ∧ RelativeSlowDecrease f :=
  ⟨fun h => ⟨LIMIT_TO_STATISTICAL f b h, LIMIT_TO_RELATIVE_SLOW_DECREASE f b h⟩,
    fun h => STATISTICAL_AND_SLOW_DECREASE_TO_LIMIT f b h.1 h.2⟩

def EventualLowerReciprocalIncrements (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ R : ℕ, ∀ n : ℕ, R ≤ n →
    -C/((n : ℝ)+1) ≤ f (n+1)-f n

theorem LOWER_RECIPROCAL_BLOCK_BOUND
    (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (R A : ℕ) (hRA : R ≤ A)
    (hstep : ∀ n : ℕ, R ≤ n →
      -C/((n : ℝ)+1) ≤ f (n+1)-f n) :
    ∀ k : ℕ, f A-f (A+k) ≤ (k : ℝ)*(C/((A : ℝ)+1)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hAk : R ≤ A+k := hRA.trans (by omega)
    have hAr : (A : ℝ) ≤ ((A+k : ℕ) : ℝ) := by
      exact_mod_cast (show A ≤ A+k by omega)
    have hden := add_le_add_right hAr (1 : ℝ)
    have hd := div_le_div_of_nonneg_left hC (by positivity : 0 < (A : ℝ)+1) hden
    have hs := hstep (A+k) hAk
    have hb : f (A+k)-f (A+k+1) ≤ C/((A : ℝ)+1) := by
      rw [neg_div] at hs
      linarith only [hs,hd]
    rw [Nat.add_succ, Nat.cast_succ]
    calc
      _ = (f A-f (A+k)) + (f (A+k)-f (A+k+1)) := by ring
      _ ≤ (k : ℝ)*(C/((A : ℝ)+1)) + C/((A : ℝ)+1) := add_le_add ih hb
      _ = _ := by ring

theorem LOWER_RECIPROCAL_IMPLIES_SLOW_DECREASE
    (f : ℕ → ℝ) (h : EventualLowerReciprocalIncrements f) :
    RelativeSlowDecrease f := by
  obtain ⟨C,hC,R,hstep⟩ := h
  intro ε hε
  let δ : ℝ := min (1/2) (ε/(4*(C+1)))
  have hden : 0 < 4*(C+1) := by linarith
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδh : δ ≤ 1/2 := min_le_left _ _
  have hδe : δ ≤ ε/(4*(C+1)) := min_le_right _ _
  have hsmall : 2*C*δ < ε := by
    have hh := (le_div_iff₀ hden).mp hδe
    nlinarith only [hh,hδ,hε]
  refine ⟨δ,hδ,R, ?_⟩
  intro A X hRA hAX hclose
  have hx : 0 ≤ (X : ℝ) := by positivity
  have hAden : 0 < (A : ℝ)+1 := by positivity
  have hXle : (X : ℝ) ≤ 2*((A : ℝ)+1) := by
    have ht := mul_le_mul_of_nonneg_right hδh hx
    nlinarith only [ht,hclose]
  have hrel : (X : ℝ)-(A : ℝ) ≤ 2*δ*((A : ℝ)+1) := by
    have ht := mul_le_mul_of_nonneg_left hXle hδ.le
    nlinarith only [ht,hclose]
  have hb := LOWER_RECIPROCAL_BLOCK_BOUND f C hC R A hRA hstep (X-A)
  rw [show A+(X-A) = X by omega, Nat.cast_sub hAX] at hb
  have hu : ((X : ℝ)-(A : ℝ))*(C/((A : ℝ)+1)) ≤ 2*C*δ := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hAden).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hrel hC]
  linarith only [hb,hu,hsmall]

def OnePointSlowDecrease (P : ApproximateSharpPresentation) : Prop :=
  ∀ m : ℕ, RelativeSlowDecrease (P.task m).primeStatistic

def OnePointLowerReciprocal (P : ApproximateSharpPresentation) : Prop :=
  ∀ m : ℕ, EventualLowerReciprocalIncrements (P.task m).primeStatistic

theorem STATISTICAL_SHARP_AND_ONE_SIDED_TO_LITERAL
    (P : ApproximateSharpPresentation) (h : StatisticalSharpReconstruction)
    (ho : OnePointSlowDecrease P) : AHVRPNT_UNCONDITIONAL := by
  apply (SHARP_AHVRPNT_IFF_COUNTABLE_CONVERGENCE P).mpr
  intro m
  let T := P.task m
  letI : NeZero T.modulus := ⟨T.modulus_ne_zero⟩
  have hs : StatisticalLimit T.primeStatistic T.zeroStatistic := by
    simpa only [PrimitiveSharpTask.primeStatistic, PrimitiveSharpTask.zeroStatistic,
      sharpPrimeStatistic, sharpZeroStatistic] using
        h T.modulus T.character T.primitive T.test
  exact STATISTICAL_AND_SLOW_DECREASE_TO_LIMIT _ _ hs (ho m)

theorem CESARO_GRAM_AND_ONE_SIDED_TO_LITERAL
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ApproximateSharpPresentation) (cut : ℕ → ℕ)
    (hc : Tendsto cut atTop atTop) (ho : OnePointSlowDecrease P)
    (h : CesaroGramRoot (globalRepairedTower U AX P) cut) :
    AHVRPNT_UNCONDITIONAL :=
  STATISTICAL_SHARP_AND_ONE_SIDED_TO_LITERAL P
    (CESARO_GRAM_TO_STATISTICAL_SHARP U AX P cut hc h) ho

theorem NATIVE_CAYLEY_CESARO_GRAM_AND_LOWER_RECIPROCAL_TO_CHALLENGERS
    (U : UniversalCompletedLFamily) (P : ApproximateSharpPresentation)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (ho : OnePointLowerReciprocal P)
    (h : CesaroGramRoot (globalRepairedTower U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P) cut) :
    CHALLENGERS U := by
  have h5 := NATIVE_CAYLEY_CESARO_GRAM_TO_FIVE_CHALLENGERS_AND_STATISTICAL_SHARP
    U P cut hc h
  have hs := STATISTICAL_SHARP_AND_ONE_SIDED_TO_LITERAL P h5.2.2.2.2.2
    (fun m => LOWER_RECIPROCAL_IMPLIES_SLOW_DECREASE _ (ho m))
  exact ⟨h5.1,hs,h5.2.1,h5.2.2.1,h5.2.2.2.1,h5.2.2.2.2.1⟩

#print axioms LIMIT_IFF_STATISTICAL_AND_SLOW_DECREASE
#print axioms LOWER_RECIPROCAL_IMPLIES_SLOW_DECREASE
#print axioms CESARO_GRAM_AND_ONE_SIDED_TO_LITERAL
#print axioms NATIVE_CAYLEY_CESARO_GRAM_AND_LOWER_RECIPROCAL_TO_CHALLENGERS

end MasterPackage.IndependentOneSidedTauberian
