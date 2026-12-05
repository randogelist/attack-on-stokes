import LanglandsAssembly.AHVRPNTFixedTailPrincipalErrorBlockBound
import LanglandsAssembly.AHVRPNTFixedResponseL1

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelUniformBase

open Finset
open AHVRPNTSharpCutoff
open AHVRPNTFixedResponseL1
open AHVRPNTFixedTailPrincipalErrorL1
open AHVRPNTFixedTailL1BlockIdentity
open AHVRPNTFixedTailPrincipalErrorBlockBound

/-!
# Uniform base terms for the moving-Abel readout

For X >= 2 the moving displacement satisfies

  0 < width X <= width 2.

The cutoff-one corrected prime sum and boundary statistic vanish identically.
Thus the only cutoff-one response is the completion correction.  That
correction is continuous on the compact strip

  0 <= b <= width 2,  |t| <= T,

so its local L1 norm is uniformly bounded in X.

The moving principal-cell block is also uniformly bounded: its nth L1 term is
at most 2 T b (n+1)^(-b-3/2), whose finite sum is at most 6 T b; then
b <= width 2.

These are precisely the two non-kernel terms needed by the literal discrete
Abel norm readout.
-/

theorem WIDTH_NONNEG (X : ℕ) : 0 ≤ width X := by
  unfold width
  positivity

theorem WIDTH_POS_OF_TWO_LE
    (X : ℕ) (hX : 2 ≤ X) :
    0 < width X := by
  unfold width
  have hx : (1 : ℝ) < (X : ℝ) := by
    exact_mod_cast (show 1 < X by omega)
  exact inv_pos.mpr (Real.sqrt_pos.2 (Real.log_pos hx))

theorem WIDTH_LE_WIDTH_TWO
    (X : ℕ) (hX : 2 ≤ X) :
    width X ≤ width 2 := by
  unfold width
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hx : (0 : ℝ) < (X : ℝ) := by positivity
  have h2x : (2 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast hX
  have hlog :
      Real.log (2 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.strictMonoOn_log.monotoneOn h2 hx h2x
  have hsqrt :
      Real.sqrt (Real.log (2 : ℝ)) ≤
        Real.sqrt (Real.log (X : ℝ)) :=
    (Real.sqrt_le_sqrt).2 hlog
  have hp2 :
      0 < Real.sqrt (Real.log (2 : ℝ)) :=
    Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  have hpX :
      0 < Real.sqrt (Real.log (X : ℝ)) := by
    have h1x : (1 : ℝ) < (X : ℝ) := by
      exact_mod_cast (show 1 < X by omega)
    exact Real.sqrt_pos.2 (Real.log_pos h1x)
  exact (inv_le_inv₀ hpX hp2).2 hsqrt

/-- Cutoff one contains neither a prime-power term nor a principal integral. -/
theorem CORRECTED_PRIME_SUM_ONE_EQ_ZERO
    {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    correctedPrimeSum χ 1 s = 0 := by
  unfold correctedPrimeSum primeSum twistCoeff
  simp

theorem BOUNDARY_SUM_ONE_EQ_ZERO
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    boundarySum χ 1 t = 0 := by
  simp [boundarySum, CORRECTED_PRIME_SUM_ONE_EQ_ZERO]

theorem FIXED_RESPONSE_ONE_EQ_COMPLETION_CORRECTION
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ) :
    fixedResponse χ 1 b t =
      (completionCorrection χ (point b t)).re := by
  simp [fixedResponse, CORRECTED_PRIME_SUM_ONE_EQ_ZERO]

private theorem digamma_continuousAt_of_re_pos
    (z : ℂ) (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z := by
  have hG :
      DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    apply
      (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hm
    have hh := congrArg Complex.re hm
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    change 0 < w.re at hw
    simp only [Complex.neg_re, Complex.natCast_re] at hh
    linarith
  have hopen : IsOpen {w : ℂ | 0 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticAt ℂ Complex.Gamma z :=
    hG.analyticAt (hopen.mem_nhds hz)
  have hc :
      ContinuousAt
        (fun w : ℂ =>
          deriv Complex.Gamma w / Complex.Gamma w) z :=
    ha.deriv.continuousAt.div ha.continuousAt
      (Complex.Gamma_ne_zero_of_re_pos hz)
  simpa only [Complex.digamma_def, logDeriv_apply] using hc

def correctionPair {q : ℕ}
    (χ : DirichletCharacter ℂ q)
    (p : ℝ × ℝ) : ℂ :=
  completionCorrection χ (point p.1 p.2)

def correctionDomain : Set (ℝ × ℝ) :=
  Ici (0 : ℝ) ×ˢ Set.univ

theorem CORRECTION_PAIR_CONTINUOUS_ON
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ContinuousOn (correctionPair χ) correctionDomain := by
  intro p hp
  classical
  let parity : ℂ := if χ.Even then 0 else 1
  have hpoint :
      ContinuousAt
        (fun z : ℝ × ℝ => point z.1 z.2) p := by
    unfold point
    fun_prop
  have hspos :
      0 < (point p.1 p.2).re := by
    simp [point]
    linarith [hp.1]
  have hi :
      ContinuousAt
        (fun z : ℝ × ℝ => (point z.1 z.2)⁻¹) p :=
    hpoint.inv₀ (by
      intro hz
      have hh := congrArg Complex.re hz
      simp only [Complex.zero_re] at hh
      linarith)
  have hpParity : 0 ≤ parity.re := by
    dsimp [parity]
    split_ifs <;> norm_num
  have harg :
      ContinuousAt
        (fun z : ℝ × ℝ =>
          (point z.1 z.2 + parity) / 2) p :=
    (hpoint.add continuousAt_const).div_const _
  have hargpos :
      0 < ((point p.1 p.2 + parity) / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re, Complex.add_re]
    positivity
  have hd :
      ContinuousAt
        (fun z : ℝ × ℝ =>
          Complex.digamma
            ((point z.1 z.2 + parity) / 2)) p :=
    (digamma_continuousAt_of_re_pos _ hargpos).comp p harg
  unfold correctionPair completionCorrection
  dsimp only
  by_cases hq : q = 1
  · simp only [if_pos hq]
    exact
      ((hi.add continuousAt_const).add
        (hd.div_const _)).continuousWithinAt
  · simp only [if_neg hq, zero_add]
    exact
      (continuousAt_const.add
        (hd.div_const _)).continuousWithinAt

def correctionStrip (T : ℝ) : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) (width 2) ×ˢ Icc (-T) T

/-- Compact-strip uniform bound for the completion correction. -/
theorem COMPLETION_CORRECTION_COMPACT_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : ℝ, b ∈ Icc (0 : ℝ) (width 2) →
      ∀ t : ℝ, t ∈ Icc (-T) T →
        ‖completionCorrection χ (point b t)‖ ≤ C := by
  let K : Set (ℝ × ℝ) := correctionStrip T
  have hK : IsCompact K :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ correctionDomain := by
    intro p hp
    exact ⟨hp.1.1, Set.mem_univ _⟩
  have hc :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          ‖correctionPair χ p‖) K :=
    (CORRECTION_PAIR_CONTINUOUS_ON χ).mono hsub |>.norm
  obtain ⟨C, hC⟩ :=
    bddAbove_def.mp (hK.bddAbove_image hc)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro b hb t ht
  have hmem :
      ‖correctionPair χ (b, t)‖ ∈
        (fun p : ℝ × ℝ => ‖correctionPair χ p‖) '' K :=
    ⟨(b, t), ⟨hb, ht⟩, rfl⟩
  exact
    (hC _ hmem).trans (le_max_left _ _)

/-- Uniform local-L1 bound for the cutoff-one moving base response. -/
theorem MOVING_BASE_RESPONSE_L1_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℕ, 2 ≤ X →
        localL1
          (fixedResponse χ 1 (width X)) T ≤ C := by
  obtain ⟨C0, hC0, hcorr⟩ :=
    COMPLETION_CORRECTION_COMPACT_BOUND χ T
  let C : ℝ := (2 * T) * C0
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro X hX
  have hbpos := WIDTH_POS_OF_TWO_LE X hX
  have hb :
      width X ∈ Icc (0 : ℝ) (width 2) :=
    ⟨WIDTH_NONNEG X, WIDTH_LE_WIDTH_TWO X hX⟩
  have hI : -T ≤ T := by linarith
  have hInt :
      IntegrableOn
        (fun t =>
          |fixedResponse χ 1 (width X) t|)
        (Icc (-T) T) :=
    (FIXED_RESPONSE_CONTINUOUS χ 1 (by omega)
      (width X) hbpos).abs.continuousOn.integrableOn_Icc
  unfold localL1
  calc
    (∫ t in Icc (-T) T,
        |fixedResponse χ 1 (width X) t|)
        ≤ ∫ _t in Icc (-T) T, C0 := by
          apply setIntegral_mono_on
          · exact hInt
          · exact continuous_const.integrableOn_Icc
          · exact measurableSet_Icc
          · intro t ht
            rw [FIXED_RESPONSE_ONE_EQ_COMPLETION_CORRECTION]
            exact
              (Complex.abs_re_le_norm _).trans
                (hcorr (width X) hb t ht)
    _ = C := by
      dsimp [C]
      simp only [integral_const,
        measureReal_restrict_apply,
        MeasurableSet.univ, univ_inter,
        Real.volume_real_Icc_of_le hI,
        smul_eq_mul]
      ring

/-- The entire moving principal-cell block is uniformly bounded in the cutoff. -/
theorem MOVING_PRINCIPAL_ERROR_BLOCK_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 0 < T)
    (X N : ℕ) (hX : 2 ≤ X) :
    ‖principalErrorBlock χ T (width X)
        (WIDTH_POS_OF_TWO_LE X hX) 0 N‖ ≤
      6 * T * width 2 := by
  let b : ℝ := width X
  have hb : 0 < b := WIDTH_POS_OF_TWO_LE X hX
  have hb2 : b ≤ width 2 := WIDTH_LE_WIDTH_TWO X hX
  have hsum :
      ‖principalErrorBlock χ T b hb 0 N‖ ≤
        (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
    unfold principalErrorBlock
    calc
      ‖∑ i ∈ range N,
          principalErrorL1 χ T b hb i‖
          ≤ ∑ i ∈ range N,
              ‖principalErrorL1 χ T b hb i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ range N,
          (2 * T) *
            (b * Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
        apply sum_le_sum
        intro i hi
        exact norm_principalErrorL1_le
          χ T b hT hb i
      _ = (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
        rw [← mul_sum]
        ring
  have hscalar :=
    PRINCIPAL_RPOW_BLOCK_SUM_LE b hb 0 N
  have hsum3 :
      (∑ i ∈ range N,
        Real.rpow ((i + 1 : ℕ) : ℝ)
          (-b - (3 / 2 : ℝ))) ≤ 3 := by
    simpa using hscalar
  calc
    ‖principalErrorBlock χ T b hb 0 N‖
        ≤ (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := hsum
    _ ≤ (2 * T * b) * 3 :=
      mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ = 6 * T * b := by ring
    _ ≤ 6 * T * width 2 := by
      exact mul_le_mul_of_nonneg_left hb2 (by positivity)

end AHVRPNTMovingAbelUniformBase
end LanglandsAssembly
