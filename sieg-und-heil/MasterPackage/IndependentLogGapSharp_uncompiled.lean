import MasterPackage.IndependentLogGapWindows_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators CompactlySupported

namespace MasterPackage.IndependentLogGapSharp

open LanglandsAssembly AHVRPNTSharpCutoff
open IndependentMovingWidthScalars IndependentMovingSharpShortGap
open IndependentSubsqrtFullMaster IndependentLogGapWindows
open IndependentLiteralTestMaster IndependentCountableSharpTests
open IndependentNormalizedMasterClosure IndependentGramMasterObstructions
open IndependentCesaroMasterEdges
open OnePointSectorGPRib SectorIdentityMinimal MomentBKQRRib

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
Use the previously established source estimate with the local parameter
K = eta*sqrt(log A). It bounds the corrected-prime variation by 666 eta.
This proves an epsilon-delta modulus at the larger scale sqrt(A log A).
The smooth completion correction is handled by its compact continuity.
-/

theorem MOVING_CORRECTED_SUM_LOG_GAP_BOUND
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A X : ℕ) (η t : ℝ)
    (hA : 1≤A) (hl : 1≤Real.log (A:ℝ))
    (hAX : A≤X) (hXA : X≤2*A)
    (hη : 0≤η) (hg : (X:ℝ)-(A:ℝ)≤η*gapScale A) :
    ‖correctedPrimeSum χ X (responsePoint X t)-
      correctedPrimeSum χ A (responsePoint A t)‖≤666*η := by
  have hu : 0<logRoot A := lt_of_lt_of_le zero_lt_one (logRoot_ge_one hl)
  let K := η*logRoot A
  have hK : 0≤K := mul_nonneg hη hu.le
  have hg' : (X:ℝ)-(A:ℝ)≤K*Real.sqrt (A:ℝ) := by
    calc
      _≤η*gapScale A := hg
      _=_ := by unfold gapScale K; ring
  have hh := MOVING_CORRECTED_SUM_SHORT_GAP χ A X K t hA hl hAX hXA hK hg'
  calc
    _≤666*K/logRoot A := hh
    _=_ := by dsimp [K]; field_simp [hu.ne'] <;> ring

/-- Uniform compact-height real-response modulus at the enlarged gap. -/
theorem MOVING_RESPONSE_LOG_GAP_SMALL
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T ε : ℝ) (hε : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∃ R : ℕ, ∀ A X : ℕ, R≤A → A≤X → X≤2*A →
      (X:ℝ)-(A:ℝ)≤η*gapScale A →
      ∀ t∈Icc (-T) T, |approxResponse χ X t-approxResponse χ A t|<ε := by
  obtain ⟨R1,hR1⟩ := CORRECTION_WIDTH_UNIFORM_SMALL χ T (ε/2) (by linarith)
  obtain ⟨R2,hR2⟩ := eventually_log_ge_one
  let η : ℝ := ε/2664
  have hη : 0<η := by dsimp [η]; positivity
  refine ⟨η,hη,max 1 (max R1 R2),?_⟩
  intro A X hA hAX hXA hg t ht
  have hA1 := (le_max_left 1 _).trans hA
  have hR := (le_max_right 1 _).trans hA
  have hc := hR1 A X ((le_max_left R1 R2).trans hR) hAX t ht
  have hp := MOVING_CORRECTED_SUM_LOG_GAP_BOUND χ A X η t hA1
    (hR2 A ((le_max_right R1 R2).trans hR)) hAX hXA hη.le hg
  have hp' : ‖correctedPrimeSum χ X (responsePoint X t)-
      correctedPrimeSum χ A (responsePoint A t)‖≤ε/4 := by
    dsimp [η] at hp
    linarith only [hp]
  unfold approxResponse
  rw [←Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans_lt
  rw [show (completionCorrection χ (responsePoint X t)-
      correctedPrimeSum χ X (responsePoint X t))-
      (completionCorrection χ (responsePoint A t)-
        correctedPrimeSum χ A (responsePoint A t)) =
      (completionCorrection χ (responsePoint X t)-
        completionCorrection χ (responsePoint A t))-
      (correctedPrimeSum χ X (responsePoint X t)-
        correctedPrimeSum χ A (responsePoint A t)) by ring]
  exact (norm_sub_le _ _).trans_lt (by linarith only [hc,hp',hε])

/-- Uniform compact-height oscillation transfers to every literal compact
test, with no bound on its derivatives. -/
theorem SHARP_STATISTIC_LOG_GAP_SMALL
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (f : TestFunction) (ε : ℝ) (hε : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∃ R : ℕ, ∀ A X : ℕ, R≤A → A≤X → X≤2*A →
      (X:ℝ)-(A:ℝ)≤η*gapScale A →
      dist (primeStatistic χ X f) (primeStatistic χ A f)<ε := by
  obtain ⟨T,hT,hTf⟩ := compact_test_height f
  let C := ∫ t : ℝ, |f t|
  have hC : 0≤C := integral_nonneg (fun _ => abs_nonneg _)
  have hpi : 0<Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  let d := ε/(2*(1+Real.pi⁻¹*C))
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨η,hη,R,hR⟩ := MOVING_RESPONSE_LOG_GAP_SMALL χ T d hd
  refine ⟨η,hη,R,?_⟩
  intro A X hA hAX hXA hg
  have hi (r : ℕ) : Integrable (fun t => f t*approxResponse χ r t) :=
    (f.continuous.mul (AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ r))
      .integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hbound : ‖∫ t : ℝ, f t*approxResponse χ X t-f t*approxResponse χ A t‖≤d*C := by
    have hh := norm_integral_le_of_norm_le
      (f.integrable.abs.const_mul d)
      (f := fun t => f t*approxResponse χ X t-f t*approxResponse χ A t)
      (Eventually.of_forall (fun t => by
        rw [←mul_sub,Real.norm_eq_abs,abs_mul]
        by_cases ht : f t=0
        · simp [ht]
        · have ht' := (hR A X hA hAX hXA hg t (hTf t ht)).le
          calc
            _≤|f t|*d := mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
            _=_ := by ring))
    simpa only [integral_const_mul,C] using hh
  have hsmall : Real.pi⁻¹*(d*C)<ε := by
    have hh : 0≤Real.pi⁻¹*C := mul_nonneg hpi.le hC
    have hden : 0<2*(1+Real.pi⁻¹*C) := by linarith
    have he : d*(2*(1+Real.pi⁻¹*C))=ε := by
      dsimp [d]
      field_simp [hden.ne']
    have hde : d+Real.pi⁻¹*(d*C)=ε/2 := by nlinarith only [he]
    linarith only [hde,hd,hε]
  rw [Real.dist_eq]
  unfold primeStatistic weightedStatistic
  rw [←mul_sub,abs_mul,abs_of_pos hpi,←integral_sub (hi X) (hi A),←Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hbound hpi.le).trans_lt hsmall

theorem SELECTED_TEST_LOG_GAP_SMALL (m : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∃ R : ℕ, ∀ A X : ℕ, R≤A → A≤X → X≤2*A →
      (X:ℝ)-(A:ℝ)≤η*gapScale A →
      dist ((literalTestAt m).primeStatistic X)
        ((literalTestAt m).primeStatistic A) < ε := by
  let T := literalTestAt m
  letI : NeZero T.modulus := ⟨T.modulus_ne_zero⟩
  have h := SHARP_STATISTIC_LOG_GAP_SMALL T.character T.test ε hε
  simpa only [T,PrimitiveSharpTask.primeStatistic,sharpPrimeStatistic] using h

/-- Low-energy local brackets now supply the selected-test convergence
without a global average bound and without the approximation provider. -/
theorem LOG_GAP_BRACKETS_TO_SELECTED_TESTS
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : LogGapGoodBrackets (packedGramEnergy (literalTestTower U AX) cut)) :
    LiteralTestConvergence := by
  let M := literalTestTower U AX
  intro m
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η,hη,A0,hA0⟩ := SELECTED_TEST_LOG_GAP_SMALL m (ε/2) (by linarith)
  obtain ⟨c,hc0,A1,hA1⟩ :=
    EVENTUAL_GRAM_THRESHOLD_FOR_RAW_COORDINATE M cut hc (4*m+1) (ε/2) (by linarith)
  obtain ⟨R,hR⟩ := h c hc0 η hη (max A0 A1)
  refine ⟨R,?_⟩
  intro X hX
  obtain ⟨A,B,hA,_,hAX,_,hXA,hg,_,hE,_⟩ := hR X hX
  have h0 := hA0 A X ((le_max_left A0 A1).trans hA) hAX hXA hg
  have h1 := hA1 A ((le_max_right A0 A1).trans hA) hE
  change |packedMoment (literalTestTower U AX) A (4*m+1)-
    packedTarget (literalTestTower U AX) (4*m+1)|<ε/2 at h1
  rw [packed_literal_test_value,packed_literal_test_target] at h1
  have h1' : dist ((literalTestAt m).primeStatistic A)
      (literalTestAt m).zeroStatistic < ε/2 := by
    simpa only [Real.dist_eq] using h1
  exact (dist_triangle ((literalTestAt m).primeStatistic X)
    ((literalTestAt m).primeStatistic A) (literalTestAt m).zeroStatistic).trans_lt
      (by linarith only [h0,h1'])

theorem LOG_GAP_BRACKETS_TO_LITERAL_SHARP
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (h : LogGapGoodBrackets (packedGramEnergy (literalTestTower U AX) cut)) :
    AHVRPNT_UNCONDITIONAL :=
  LITERAL_TEST_CONVERGENCE_IFF_SHARP.mp
    (LOG_GAP_BRACKETS_TO_SELECTED_TESTS U AX cut hc h)

#print axioms MOVING_CORRECTED_SUM_LOG_GAP_BOUND
#print axioms MOVING_RESPONSE_LOG_GAP_SMALL
#print axioms SHARP_STATISTIC_LOG_GAP_SMALL
#print axioms LOG_GAP_BRACKETS_TO_LITERAL_SHARP

end MasterPackage.IndependentLogGapSharp
