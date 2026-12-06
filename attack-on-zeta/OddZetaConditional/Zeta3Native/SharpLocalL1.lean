import LanglandsAssembly.AHVRPNTSharpCutoffDuality
import LanglandsAssembly.AHVRPNTMovingAbelUniformBase

/-!
# Literal corrected-prime-sum L1 control from sharp AHVRPNT

The input is the project's actual sharp-reconstruction proposition. The proof
composes its proved native duality endpoint with the proved uniform completion
correction bound. The output controls the literal corrected prime sum, without
a raw-character estimate, ordinary PNT, or a new project axiom.

This is the first analytic bridge toward the separate sharp-input cofinal
denominator route. It does not assert that the remaining window/finite-sum
bridges have been supplied, and does not change the existing soft-A endpoint.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.AHVRPNTMovingAbelUniformBase
open LanglandsAssembly.AHVRPNTFixedResponseL1

namespace Zeta3Native.SharpLocalL1

/-- Real part of the actual corrected prime sum at the moving abscissa. -/
def correctedReal {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (correctedPrimeSum χ X (responsePoint X t)).re

theorem correctedReal_eq_base_sub_response {q : ℕ}
    (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) :
    correctedReal χ X t =
      fixedResponse χ 1 (width X) t - approxResponse χ X t := by
  rw [FIXED_RESPONSE_ONE_EQ_COMPLETION_CORRECTION]
  simp only [correctedReal, approxResponse, responsePoint, Complex.sub_re]
  ring

/-- Triangle inequality for the project's literal compact-height L1 quantity. -/
theorem localL1_sub_le_of_continuous (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (T : ℝ) :
    localL1 (fun t => f t - g t) T ≤ localL1 f T + localL1 g T := by
  have hfi : IntegrableOn (fun t => |f t|) (Icc (-T) T) :=
    hf.abs.continuousOn.integrableOn_Icc
  have hgi : IntegrableOn (fun t => |g t|) (Icc (-T) T) :=
    hg.abs.continuousOn.integrableOn_Icc
  have hdi : IntegrableOn (fun t => |f t - g t|) (Icc (-T) T) :=
    (hf.sub hg).abs.continuousOn.integrableOn_Icc
  unfold localL1
  calc
    (∫ t in Icc (-T) T, |f t - g t|) ≤
        ∫ t in Icc (-T) T, |f t| + |g t| := by
      apply setIntegral_mono_on hdi (hfi.add hgi) measurableSet_Icc
      intro t _
      calc
        |f t - g t| = |f t + (-g t)| := by rw [sub_eq_add_neg]
        _ ≤ |f t| + |-g t| := abs_add _ _
        _ = |f t| + |g t| := by rw [abs_neg]
    _ = (∫ t in Icc (-T) T, |f t|) +
        ∫ t in Icc (-T) T, |g t| := integral_add hfi hgi

/-- Uniform compact-height L1 control of the literal corrected arithmetic sum. -/
def CorrectedLocalL1Bound {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ B : ℝ, 0 ≤ B ∧
    ∀ X : ℕ, 2 ≤ X → localL1 (correctedReal χ X) T ≤ B

theorem correctedLocalL1Bound_of_sharpReconstruction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hSharp : SharpReconstruction χ) :
    CorrectedLocalL1Bound χ := by
  intro T hT
  obtain ⟨B, hB, hresponse⟩ :=
    AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY χ hSharp T hT
  obtain ⟨A, hA, hbase⟩ := MOVING_BASE_RESPONSE_L1_BOUND χ T hT
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro X hX
  have hf : Continuous (fixedResponse χ 1 (width X)) :=
    FIXED_RESPONSE_CONTINUOUS χ 1 (by omega) (width X)
      (WIDTH_POS_OF_TWO_LE X hX)
  have hg : Continuous (approxResponse χ X) :=
    AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ X
  have hid : correctedReal χ X =
      fun t => fixedResponse χ 1 (width X) t - approxResponse χ X t :=
    funext (correctedReal_eq_base_sub_response χ X)
  rw [hid]
  exact (localL1_sub_le_of_continuous _ _ hf hg T).trans
    (add_le_add (hbase X hX) (hresponse X))

theorem principal_correctedLocalL1Bound_of_sharpReconstruction
    (hSharp : SharpReconstruction (1 : DirichletCharacter ℂ 1)) :
    CorrectedLocalL1Bound (1 : DirichletCharacter ℂ 1) :=
  correctedLocalL1Bound_of_sharpReconstruction _ hSharp

end Zeta3Native.SharpLocalL1
