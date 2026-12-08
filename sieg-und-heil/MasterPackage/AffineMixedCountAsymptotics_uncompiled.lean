import MasterPackage.LogWeightRemoval_uncompiled
import MasterPackage.ExactPrimeWordAsymptotic_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.AffineMixedCountAsymptotics

open ChallengerDefinitions ArithmeticSpecialisations AffineCorrelationSectorGPRib
open AffinePrimePowerNativeBoundV32 AffinePrimePowerStrippingV31 AffineLocalDichotomy
open MixedPatternAsymptotic ExactPrimeWordAsymptotic ExactPrimeWordEdges
open AffineSingularSeriesConvergenceV34 LogWeightRemoval

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.
Instantiate the generic logarithmic deweighting theorem with the literal
affine Mangoldt product, on any support consisting of actual prime patterns.
Finite exclusion, exact prime-word and consecutive-gap counts therefore
inherit the same singular-series constants under their explicit weighted
correlation hypotheses. All systems and all gaps are fixed before X tends
to infinity. This is not a uniform moving-gap asymptotic.
-/

/-- For fixed S, every affine prime value through cutoff X has logarithm
at most (2-a) log X, eventually in X for every a<1. -/
theorem eventual_affine_log_upper
    (S : FiniteAffineSystem) (a : ℝ) (ha : a < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n ≤ X → S.PrimePatternAt n →
      ∀ L ∈ S.forms,
        ArithmeticFunction.vonMangoldt (L.eval n) ≤ (2-a)*Real.log (X : ℝ) := by
  let A := affineEnvelopeCoefficient S
  have hA : 0 < A := affineEnvelopeCoefficient_pos S
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have hδ : 0 < 1-a := by linarith
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hNat
  have he := (tendsto_atTop.1 hLog) (Real.log (2*(A : ℝ))/(1-a))
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with X hXlog hX2
  intro n hn hp L hL
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hval : L.eval n ≤ A*(2*X) := by
    exact (affine_eval_le_envelope S L hL n X hn).trans
      (Nat.mul_le_mul_left A (by omega))
  have hvalr : (L.eval n : ℝ) ≤ (2*(A : ℝ))*(X : ℝ) := by
    have hh : (L.eval n : ℝ) ≤ (A : ℝ)*(2*(X : ℝ)) := by exact_mod_cast hval
    calc
      _ ≤ (A : ℝ)*(2*(X : ℝ)) := hh
      _ = _ := by ring
  have hpL := hp L hL
  have hpos : 0 < (L.eval n : ℝ) := by exact_mod_cast hpL.pos
  have hAbsorb : Real.log (2*(A : ℝ)) ≤ (1-a)*Real.log (X : ℝ) := by
    have hh := (div_le_iff₀ hδ).mp hXlog
    simpa only [mul_comm] using hh
  rw [ArithmeticFunction.vonMangoldt_apply_prime hpL]
  calc
    _ ≤ Real.log ((2*(A : ℝ))*(X : ℝ)) := Real.log_le_log hpos hvalr
    _ = Real.log (2*(A : ℝ)) + Real.log (X : ℝ) :=
      Real.log_mul (by positivity) hx.ne'
    _ ≤ _ := by linarith

theorem affine_log_lower
    (S : FiniteAffineSystem) (hS : S.PositiveSlopes)
    (a : ℝ) (X n : ℕ) (hX : 2 ≤ X)
    (hn : (X : ℝ)^a < (n : ℝ)) (hp : S.PrimePatternAt n)
    (L : AffineForm) (hL : L ∈ S.forms) :
    a * Real.log (X : ℝ) ≤ ArithmeticFunction.vonMangoldt (L.eval n) := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hnv : (n : ℝ) ≤ (L.eval n : ℝ) := by
    exact_mod_cast affine_eval_ge_start L (hS L hL) n
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hx a) (hn.le.trans hnv)
  rw [Real.log_rpow hx a] at hl
  rw [ArithmeticFunction.vonMangoldt_apply_prime (hp L hL)]
  exact hl

/-- No extra support assumptions enter the logarithmic comparison:
the support only has to imply literal simultaneous primality. -/
theorem AFFINE_SUPPORT_WEIGHTED_TO_UNWEIGHTED
    (S : FiniteAffineSystem) (hS : S.PositiveSlopes)
    (P : ℕ → Prop) (hSupport : ∀ n, P n → S.PrimePatternAt n)
    {σ : ℝ}
    (hMass : Tendsto (normalizedMass P S.mangoldtProduct) atTop (𝓝 σ)) :
    Tendsto (normalizedCount P S.forms.card) atTop (𝓝 σ) := by
  apply LOG_WEIGHT_REMOVAL P S.mangoldtProduct S.forms.card
    (fun n _ => mangoldtProduct_nonneg S n) hMass
  intro a ha ha1
  filter_upwards [eventual_affine_log_upper S a ha1,
    eventually_ge_atTop (2 : ℕ)] with X hUpper hX
  have hlog : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  refine ⟨?_,?_⟩
  · intro n hn hNX hp
    unfold FiniteAffineSystem.mangoldtProduct
    calc
      _ ≤ ∏ L ∈ S.forms, (2-a)*Real.log (X : ℝ) := by
        apply Finset.prod_le_prod
        · intro L _
          exact ArithmeticFunction.vonMangoldt_nonneg
        · intro L hL
          exact hUpper n hNX (hSupport n hp) L hL
      _ = _ := by rw [Finset.prod_const]
  · intro n hNX hna hp
    unfold FiniteAffineSystem.mangoldtProduct
    calc
      _ = ∏ L ∈ S.forms, a*Real.log (X : ℝ) := by rw [Finset.prod_const]
      _ ≤ _ := by
        apply Finset.prod_le_prod
        · intro L _
          exact mul_nonneg ha.le hlog
        · intro L hL
          exact affine_log_lower S hS a X n hX hna (hSupport n hp) L hL

/-- Full affine correlation directly gives the standard prime-pattern count
asymptotic with the genuine singular series. -/
theorem AFFINE_PATTERN_UNWEIGHTED_ASYMPTOTIC
    (hCorr : AffineNormalizedCorrelationSector)
    (S : FiniteAffineSystem) (hS : S.Eligible) :
    Tendsto (fun X : ℕ =>
      (affineTailPrimePatternCount S 1 X : ℝ) *
        (Real.log (X : ℝ))^S.forms.card/(X : ℝ))
      atTop (𝓝 S.singularSeries) := by
  have h := primePatternMass_normalized_limit S hS.2.1 (hCorr S hS)
  exact AFFINE_SUPPORT_WEIGHTED_TO_UNWEIGHTED S hS.2.1 S.PrimePatternAt
    (fun _ hp => hp) h

def mixedPatternAt (S : FiniteAffineSystem) (F : Finset AffineForm)
    (n : ℕ) : Prop :=
  S.PrimePatternAt n ∧ ∀ K ∈ F, ¬ (K.eval n).Prime

def mixedPatternCount (S : FiniteAffineSystem) (F : Finset AffineForm)
    (X : ℕ) : ℕ :=
  supportCount (mixedPatternAt S F) 1 X

theorem MIXED_PATTERN_UNWEIGHTED_ASYMPTOTIC
    (hCorr : AffineNormalizedCorrelationSector)
    (S : FiniteAffineSystem) (hS : S.Eligible)
    (F : Finset AffineForm) (hDistinct : ∀ K ∈ F, K ∉ S.forms)
    (hSlopes : ∀ K ∈ F, 0 < K.slope) :
    Tendsto (fun X : ℕ => (mixedPatternCount S F X : ℝ) *
      (Real.log (X : ℝ))^S.forms.card/(X : ℝ))
      atTop (𝓝 S.singularSeries) := by
  have h := MIXED_PRIME_MASS_NORMALIZED_LIMIT hCorr S hS F hDistinct hSlopes
  exact AFFINE_SUPPORT_WEIGHTED_TO_UNWEIGHTED S hS.2.1 (mixedPatternAt S F)
    (fun n hp => hp.1) h

theorem shift_system_card (H : ShiftPattern) :
    H.toAffineSystem.forms.card = H.shifts.card := by
  classical
  change (H.shifts.image (fun a => (⟨1,a⟩ : AffineForm))).card = H.shifts.card
  apply Finset.card_image_of_injective
  intro a b hab
  exact congrArg AffineForm.intercept hab

def exactWordCount (H : ShiftPattern) (D X : ℕ) : ℕ :=
  supportCount (ExactPrimeWordAt H D) 1 X

theorem EXACT_PRIME_WORD_UNWEIGHTED_ASYMPTOTIC
    (hCorr : AffineNormalizedCorrelationSector)
    (H : ShiftPattern) (D : ℕ) (hne : H.Nonempty)
    (ha : H.Admissible) (hs : WordSupported H D) :
    Tendsto (fun X : ℕ => (exactWordCount H D X : ℝ) *
      (Real.log (X : ℝ))^H.shifts.card/(X : ℝ))
      atTop (𝓝 H.singularSeries) := by
  have hMass := EXACT_PRIME_WORD_WEIGHTED_ASYMPTOTIC hCorr H D hne ha hs
  have h := AFFINE_SUPPORT_WEIGHTED_TO_UNWEIGHTED H.toAffineSystem
    (shiftPattern_eligible H hne ha).2.1 (ExactPrimeWordAt H D)
    (fun n hp => ((mixed_pattern_iff_exact_word H D n hs).mpr hp).1) hMass
  simpa only [normalizedCount, exactWordCount, shift_system_card] using h

def consecutiveGapCount (d X : ℕ) : ℕ :=
  supportCount (fun n => ConsecutivePrimePairAt n d) 1 X

theorem consecutiveGapCount_eq_wordCount (d X : ℕ) (hd : 0 < d) :
    consecutiveGapCount d X = exactWordCount (pairPattern d) d X := by
  classical
  unfold consecutiveGapCount exactWordCount supportCount
  congr 1
  ext n
  simp only [Finset.mem_filter]
  rw [consecutive_iff_pair_word d n hd]

theorem pairPattern_card (d : ℕ) (hd : 0 < d) :
    (pairPattern d).shifts.card = 2 := by
  have hne : (0 : ℕ) ≠ d := by omega
  simp [pairPattern,hne]

/-- Quantitative Polignac in ordinary unweighted counts, rather than a
logarithmic surrogate. The normalization is log(X)^2/X. -/
theorem CONSECUTIVE_GAP_UNWEIGHTED_ASYMPTOTIC
    (hCorr : AffineNormalizedCorrelationSector) (d : ℕ)
    (hd : 0 < d) (he : 2 ∣ d) :
    Tendsto (fun X : ℕ => (consecutiveGapCount d X : ℝ) *
      (Real.log (X : ℝ))^2/(X : ℝ))
      atTop (𝓝 (pairPattern d).singularSeries) := by
  have hn : (pairPattern d).Nonempty := by simp [pairPattern,ShiftPattern.Nonempty]
  have hs : WordSupported (pairPattern d) d := by
    intro h hh
    have hmem : h = 0 ∨ h = d := by simpa [pairPattern] using hh
    omega
  have h := EXACT_PRIME_WORD_UNWEIGHTED_ASYMPTOTIC hCorr
    (pairPattern d) d hn (even_pair_admissible d he) hs
  have heq : (fun X : ℕ => (consecutiveGapCount d X : ℝ) *
      (Real.log (X : ℝ))^2/(X : ℝ)) =
      (fun X : ℕ => (exactWordCount (pairPattern d) d X : ℝ) *
        (Real.log (X : ℝ))^(pairPattern d).shifts.card/(X : ℝ)) := by
    funext X
    rw [consecutiveGapCount_eq_wordCount d X hd, pairPattern_card d hd]
  rw [heq]
  exact h

theorem CONSECUTIVE_GAP_POSITIVE_COUNT_ASYMPTOTIC
    (hCorr : AffineNormalizedCorrelationSector) (d : ℕ)
    (hd : 0 < d) (he : 2 ∣ d) :
    0 < (pairPattern d).singularSeries ∧
      Tendsto (fun X : ℕ => (consecutiveGapCount d X : ℝ) *
        (Real.log (X : ℝ))^2/(X : ℝ))
        atTop (𝓝 (pairPattern d).singularSeries) := by
  have hn : (pairPattern d).Nonempty := by simp [pairPattern,ShiftPattern.Nonempty]
  exact ⟨(ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE _
    (shiftPattern_eligible _ hn (even_pair_admissible d he))).2,
    CONSECUTIVE_GAP_UNWEIGHTED_ASYMPTOTIC hCorr d hd he⟩

/-- Direct exit from the already registered literal affine GP coordinate. -/
theorem LITERAL_AFFINE_GP_TO_CONSECUTIVE_GAP_COUNT
    (h : GPTraceMomentRib.GPTraceMomentAt affineCorrelationTraceData
      .affineCorrelation) :
    ∀ d : ℕ, 0 < d → 2 ∣ d →
      0 < (pairPattern d).singularSeries ∧
        Tendsto (fun X : ℕ => (consecutiveGapCount d X : ℝ) *
          (Real.log (X : ℝ))^2/(X : ℝ))
          atTop (𝓝 (pairPattern d).singularSeries) := by
  intro d hd he
  exact CONSECUTIVE_GAP_POSITIVE_COUNT_ASYMPTOTIC
    (AFFINE_CORRELATION_TRACE_TO_SECTOR h) d hd he

#print axioms AFFINE_SUPPORT_WEIGHTED_TO_UNWEIGHTED
#print axioms AFFINE_PATTERN_UNWEIGHTED_ASYMPTOTIC
#print axioms MIXED_PATTERN_UNWEIGHTED_ASYMPTOTIC
#print axioms EXACT_PRIME_WORD_UNWEIGHTED_ASYMPTOTIC
#print axioms CONSECUTIVE_GAP_POSITIVE_COUNT_ASYMPTOTIC
#print axioms LITERAL_AFFINE_GP_TO_CONSECUTIVE_GAP_COUNT

end MasterPackage.AffineMixedCountAsymptotics
