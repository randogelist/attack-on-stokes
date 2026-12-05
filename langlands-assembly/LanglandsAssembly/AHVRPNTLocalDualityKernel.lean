import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported

namespace LanglandsAssembly
namespace AHVRPNTLocalDualityKernel

open AHVRPNTSharpCutoff

/-- A compactly supported cutoff which is identically one on the target interval. -/
structure LocalCutoff (T : ℝ) where
  eta : TestFunction
  one_on : ∀ t ∈ Icc (-T) T, eta t = 1
  nonneg : ∀ t, 0 ≤ eta t
  le_one : ∀ t, eta t ≤ 1

/-- Urysohn supplies the cutoff needed for the local Banach--Steinhaus argument. -/
theorem localCutoff_nonempty (T : ℝ) (hT : 0 < T) :
    Nonempty (LocalCutoff T) := by
  have hsub : Icc (-T) T ⊆ Ioo (-T - 1) (T + 1) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨f, hone, hcomp, _hsupp, hb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (X := ℝ) isCompact_Icc isOpen_Ioo hsub
  let eta : TestFunction := ⟨f, hcomp⟩
  refine ⟨⟨eta, ?_, ?_, ?_⟩⟩
  · intro t ht
    simpa [eta] using hone ht
  · intro t
    exact (hb t).1
  · intro t
    exact (hb t).2

/-- Multiply a bounded continuous test by the fixed compact cutoff. -/
def cutoffTest {T : ℝ} (C : LocalCutoff T)
    (g : BoundedContinuousFunction ℝ ℝ) : TestFunction where
  toContinuousMap :=
    ⟨fun t => C.eta t * g t,
      (map_continuous C.eta).mul (map_continuous g)⟩
  hasCompactSupport' :=
    C.eta.hasCompactSupport.mul_right

@[simp] theorem cutoffTest_apply {T : ℝ} (C : LocalCutoff T)
    (g : BoundedContinuousFunction ℝ ℝ) (t : ℝ) :
    cutoffTest C g t = C.eta t * g t := rfl

theorem cutoffTest_add {T : ℝ} (C : LocalCutoff T)
    (g h : BoundedContinuousFunction ℝ ℝ) :
    cutoffTest C (g + h) = cutoffTest C g + cutoffTest C h := by
  ext t
  simp [cutoffTest]
  ring

theorem cutoffTest_smul {T : ℝ} (C : LocalCutoff T)
    (a : ℝ) (g : BoundedContinuousFunction ℝ ℝ) :
    cutoffTest C (a • g) = a • cutoffTest C g := by
  ext t
  simp [cutoffTest]
  ring

/-- The arithmetic regularity input needed by the generic local-duality construction. -/
def ApproxResponseContinuous {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ X : ℕ, Continuous (approxResponse χ X)

private theorem cutoff_response_integrable
    {T : ℝ} (C : LocalCutoff T) {r : ℝ → ℝ} (hr : Continuous r)
    (g : BoundedContinuousFunction ℝ ℝ) :
    Integrable (fun t => cutoffTest C g t * r t) := by
  exact
    (((map_continuous (cutoffTest C g)).mul hr).integrable_of_hasCompactSupport
      (cutoffTest C g).hasCompactSupport)

private theorem cutoff_abs_response_integrable
    {T : ℝ} (C : LocalCutoff T) {r : ℝ → ℝ} (hr : Continuous r) :
    Integrable (fun t => |C.eta t * r t|) := by
  have hc : Continuous (fun t => C.eta t * r t) :=
    (map_continuous C.eta).mul hr
  exact hc.abs.integrable_of_hasCompactSupport C.eta.hasCompactSupport.mul_right

/-- The integral functional attached to one finite response. -/
def densityFunctional
    {T : ℝ} (C : LocalCutoff T) {r : ℝ → ℝ} (hr : Continuous r) :
    BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ := by
  let B : ℝ :=
    ‖(Real.pi⁻¹ : ℝ)‖ * ∫ t : ℝ, |C.eta t * r t|
  let L : BoundedContinuousFunction ℝ ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g =>
        Real.pi⁻¹ * ∫ t : ℝ, cutoffTest C g t * r t
      map_add' := by
        intro g h
        have hg := cutoff_response_integrable C hr g
        have hh := cutoff_response_integrable C hr h
        rw [cutoffTest_add]
        simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply]
        rw [show (fun t => (cutoffTest C g t + cutoffTest C h t) * r t) =
            (fun t => cutoffTest C g t * r t + cutoffTest C h t * r t) by
              funext t; ring]
        rw [integral_add hg hh]
        ring
      map_smul' := by
        intro a g
        rw [cutoffTest_smul]
        simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [show (fun t => (a * cutoffTest C g t) * r t) =
            (fun t => a * (cutoffTest C g t * r t)) by
              funext t; ring]
        rw [integral_const_mul]
        ring }
  exact LinearMap.mkContinuous L B (by
    intro g
    have hbase := cutoff_abs_response_integrable C hr
    have hdom :
        ∀ᵐ t : ℝ,
          ‖cutoffTest C g t * r t‖ ≤
            ‖g‖ * |C.eta t * r t| := by
      apply Filter.Eventually.of_forall
      intro t
      rw [Real.norm_eq_abs, abs_mul, cutoffTest_apply, abs_mul]
      have hg := BoundedContinuousFunction.norm_coe_le_norm g t
      nlinarith [abs_nonneg (C.eta t), abs_nonneg (r t)]
    have hi :=
      norm_integral_le_of_norm_le
        (hbase.const_mul ‖g‖) hdom
    rw [integral_const_mul] at hi
    change ‖Real.pi⁻¹ * ∫ t : ℝ, cutoffTest C g t * r t‖ ≤ B * ‖g‖
    rw [norm_mul, Real.norm_eq_abs]
    dsimp [B]
    calc
      _ ≤ ‖(Real.pi⁻¹ : ℝ)‖ *
          (‖g‖ * ∫ t : ℝ, |C.eta t * r t|) :=
        mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = _ := by ring)

/-- Continuous bounded approximation to the sign of a real function. -/
def signApprox {r : ℝ → ℝ} (hr : Continuous r) (n : ℕ) :
    BoundedContinuousFunction ℝ ℝ := by
  let eps : ℝ := 1 / ((n : ℝ) + 1)
  let f : ℝ → ℝ := fun t => r t / (|r t| + eps)
  have heps : 0 < eps := by
    dsimp [eps]
    positivity
  have hf : Continuous f := by
    dsimp [f]
    exact hr.div (hr.abs.add continuous_const)
      (fun t => ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg _) heps))
  exact BoundedContinuousFunction.ofNormedAddCommGroup f hf 1 (by
    intro t
    dsimp [f]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos
      (add_pos_of_nonneg_of_pos (abs_nonneg _) heps)]
    exact (div_le_one (add_pos_of_nonneg_of_pos (abs_nonneg _) heps)).2
      (by linarith [abs_nonneg (r t)]))

theorem signApprox_norm_le_one {r : ℝ → ℝ} (hr : Continuous r) (n : ℕ) :
    ‖signApprox hr n‖ ≤ 1 := by
  apply BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
  · dsimp [signApprox]
  · norm_num
  · intro t
    dsimp [signApprox]
    rw [Real.norm_eq_abs, abs_div]
    have heps : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
    rw [abs_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) heps)]
    exact (div_le_one (add_pos_of_nonneg_of_pos (abs_nonneg _) heps)).2
      (by linarith [abs_nonneg (r t)])

private theorem signApprox_mul_tendsto
    {r : ℝ → ℝ} (hr : Continuous r) (t : ℝ) :
    Tendsto (fun n : ℕ => signApprox hr n t * r t)
      atTop (𝓝 |r t|) := by
  by_cases hz : r t = 0
  · simp [signApprox, hz]
  · have heps :
        Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ))
          atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc :
        ContinuousAt
          (fun e : ℝ => r t / (|r t| + e) * r t) 0 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.div continuousAt_const
        (continuousAt_const.add continuousAt_id)
      simpa using abs_ne_zero.mpr hz
    have hlim := hc.tendsto.comp heps
    convert hlim using 1
    · ext n
      simp [signApprox]
    · have ha : |r t| ≠ 0 := abs_ne_zero.mpr hz
      field_simp [ha]
      rw [sq_abs]

/--
Generic local L1/operator-norm duality for a continuous density with a cutoff
equal to one on the target interval.
-/
theorem localL1_le_pi_opNorm
    {T : ℝ} (C : LocalCutoff T) {r : ℝ → ℝ} (hr : Continuous r) :
    localL1 r T ≤ Real.pi * ‖densityFunctional C hr‖ := by
  let F : ℕ → ℝ → ℝ :=
    fun n t => C.eta t * signApprox hr n t * r t
  let G : ℝ → ℝ := fun t => C.eta t * |r t|
  have hG : Integrable G := by
    have hc : Continuous G := (map_continuous C.eta).mul hr.abs
    exact hc.integrable_of_hasCompactSupport C.eta.hasCompactSupport.mul_right
  have hFm : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    exact
      (((map_continuous C.eta).mul (map_continuous (signApprox hr n))).mul hr)
        .aestronglyMeasurable
  have hdom : ∀ n, ∀ᵐ t : ℝ ∂volume, ‖F n t‖ ≤ G t := by
    intro n
    apply Filter.Eventually.of_forall
    intro t
    have hn := signApprox_norm_le_one hr n
    have hp := BoundedContinuousFunction.norm_coe_le_norm (signApprox hr n) t
    have heta := C.nonneg t
    dsimp [F, G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg heta]
    have hsg : |signApprox hr n t| ≤ 1 := by
      simpa [Real.norm_eq_abs] using hp.trans hn
    nlinarith [abs_nonneg (r t)]
  have hlim : ∀ᵐ t : ℝ ∂volume,
      Tendsto (fun n => F n t) atTop (𝓝 (G t)) := by
    apply Filter.Eventually.of_forall
    intro t
    dsimp [F, G]
    simpa only [mul_assoc] using
      (signApprox_mul_tendsto hr t).const_mul (C.eta t)
  have hint :
      Tendsto (fun n => ∫ t : ℝ, F n t) atTop (𝓝 (∫ t : ℝ, G t)) :=
    tendsto_integral_of_dominated_convergence G hFm hG hdom hlim
  have hfun :
      Tendsto
        (fun n => densityFunctional C hr (signApprox hr n))
        atTop
        (𝓝 (Real.pi⁻¹ * ∫ t : ℝ, G t)) := by
    simpa [densityFunctional, F, cutoffTest, mul_assoc] using
      hint.const_mul Real.pi⁻¹
  have hle :
      Real.pi⁻¹ * ∫ t : ℝ, G t ≤ ‖densityFunctional C hr‖ := by
    apply le_of_tendsto hfun
    filter_upwards with n
    have hop := (densityFunctional C hr).le_opNorm (signApprox hr n)
    have hn := signApprox_norm_le_one hr n
    have hnonneg : 0 ≤ densityFunctional C hr (signApprox hr n) := by
      dsimp [densityFunctional]
      have hfi : 0 ≤ ∫ t : ℝ, F n t := by
        apply integral_nonneg
        intro t
        dsimp [F, signApprox]
        have heps : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
        have heta := C.nonneg t
        have hden : 0 < |r t| + 1 / ((n : ℝ) + 1) :=
          add_pos_of_nonneg_of_pos (abs_nonneg _) heps
        have hsq : 0 ≤ r t * r t := mul_self_nonneg _
        rw [cutoffTest_apply]
        dsimp [signApprox]
        positivity
      have hpi : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
      positivity
    calc
      densityFunctional C hr (signApprox hr n)
          ≤ ‖densityFunctional C hr (signApprox hr n)‖ := by
            simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ ≤ ‖densityFunctional C hr‖ * ‖signApprox hr n‖ := hop
      _ ≤ ‖densityFunctional C hr‖ * 1 := by
        gcongr
      _ = _ := mul_one _
  have hlocal :
      localL1 r T ≤ ∫ t : ℝ, G t := by
    unfold localL1
    have hGI : Integrable G := hG
    calc
      ∫ t in Icc (-T) T, |r t|
          = ∫ t in Icc (-T) T, G t := by
              apply setIntegral_congr_fun measurableSet_Icc
              intro t ht
              dsimp [G]
              rw [C.one_on t ht, one_mul]
      _ ≤ ∫ t : ℝ, G t := by
              exact setIntegral_le_integral hGI
                (Filter.Eventually.of_forall fun t => by
                  dsimp [G]
                  exact mul_nonneg (C.nonneg t) (abs_nonneg _))
  have hpi : 0 < Real.pi := Real.pi_pos
  calc
    localL1 r T ≤ ∫ t : ℝ, G t := hlocal
    _ = Real.pi * (Real.pi⁻¹ * ∫ t : ℝ, G t) := by
      field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi * ‖densityFunctional C hr‖ :=
      mul_le_mul_of_nonneg_left hle hpi.le

/--
A continuous finite sharp response supplies the exact local-duality provider
used by the existing Banach--Steinhaus theorem.
-/
def localDualityProviderOfContinuous
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 0 < T)
    (hcont : ApproxResponseContinuous χ) :
    LocalDualityProvider χ T := by
  let C : LocalCutoff T := Classical.choice (localCutoff_nonempty T hT)
  refine
    { test := cutoffTest C
      functional := fun X => densityFunctional C (hcont X)
      evaluate := ?_
      norm_control := ?_ }
  · intro X g
    rfl
  · intro X
    exact localL1_le_pi_opNorm C (hcont X)

/-- Hence response continuity removes LocalDuality as an independent provider. -/
theorem localDualityTarget_of_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hcont : ApproxResponseContinuous χ) :
    ∀ T : ℝ, 0 < T → LocalDualityProvider χ T :=
  fun T hT => localDualityProviderOfContinuous χ T hT hcont

#print axioms localCutoff_nonempty
#print axioms localL1_le_pi_opNorm
#print axioms localDualityProviderOfContinuous
#print axioms localDualityTarget_of_continuous

end AHVRPNTLocalDualityKernel
end LanglandsAssembly
