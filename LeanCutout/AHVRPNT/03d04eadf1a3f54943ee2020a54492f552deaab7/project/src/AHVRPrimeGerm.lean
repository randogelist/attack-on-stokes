import AHVRPrimeResponse
import AHVRPrimeEuler
import Mathlib.Analysis.Complex.Convex

/-! Continue the limit of the normalized Euler cutoffs from the open
half-plane of absolute convergence. Boundary testing of that continuation
recovers the analytic zero multiplicities. This order of operations never
evaluates an uncontinued finite prime cutoff near the critical line. -/

noncomputable section
open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

def responseHalfPlane : Set ℂ := {s | (1 / 2 : ℝ) < s.re}

/-- Arithmetic initial values determine a germ using the actual finite
prime-power sums, the pole subtraction and the Archimedean normalization. -/
def EulerNormalizedPrimeLimit {q : ℕ} (χ : DirichletCharacter ℂ q) (D : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re →
    Tendsto (fun X : ℕ => completionCorrection χ s - correctedPrimeSum χ X s)
      atTop (𝓝 (D s))

/-- The normalization of the continued response is unique on its open half-plane. -/
theorem eulerNormalizedPrimeLimit_unique {q : ℕ} (χ : DirichletCharacter ℂ q)
    {D G : ℂ → ℂ} (hD : DifferentiableOn ℂ D responseHalfPlane)
    (hG : DifferentiableOn ℂ G responseHalfPlane) (hDE : EulerNormalizedPrimeLimit χ D)
    (hGE : EulerNormalizedPrimeLimit χ G) : EqOn G D responseHalfPlane := by
  have ho : IsOpen responseHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by norm_num
  have hinitial : G =ᶠ[𝓝 (2 : ℂ)] D := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2] with s hs
    exact tendsto_nhds_unique (hGE s hs) (hDE s hs)
  exact (hG.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hD.analyticOnNhd ho)
    (_root_.convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected
    (z₀ := (2 : ℂ)) (by norm_num [responseHalfPlane]) hinitial

/-- Reconstruction using the unique holomorphic continuation of the prime data,
tested against every compactly supported continuous real function. Uniqueness
is on the half-plane on which the continuation is prescribed. -/
def ContinuedPrimeReconstruction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ D : ℂ → ℂ, DifferentiableOn ℂ D responseHalfPlane ∧ EulerNormalizedPrimeLimit χ D ∧
    (∀ G : ℂ → ℂ, DifferentiableOn ℂ G responseHalfPlane → EulerNormalizedPrimeLimit χ G →
      EqOn G D responseHalfPlane) ∧
    ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun X : ℕ => weightedStatistic (fun t => (D (responsePoint X t)).re) f)
        atTop (𝓝 (zeroStatistic χ f))

end AHVR.PrimeReconstruction

namespace AHVR

open PrimeReconstruction

theorem zeroCountingMeasure_from_continuedPrimePowers_of_witness {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {ι : Type} {γ : ι → ℝ}
    (w : CharacterWitness χ ι γ) : ContinuedPrimeReconstruction χ := by
  have hd : DifferentiableOn ℂ (characterResponse χ) responseHalfPlane := by
    intro s hs
    have ha := (Character.completion_differentiable χ).analyticAt s
    exact (ha.deriv.div ha (Character.completion_ne_zero_right χ hs)).differentiableAt.differentiableWithinAt
  have hpowers : EulerNormalizedPrimeLimit χ (characterResponse χ) :=
    fun _ hs => correctedResponse_tendsto_euler χ hp hs
  exact ⟨characterResponse χ, hd, hpowers,
    fun _ hg he => eulerNormalizedPrimeLimit_unique χ hd hg hpowers he,
    fun f => zeroStatistic_from_logDerivative χ w f⟩

/-- For each primitive character, AHVR yields the arithmetic reconstruction
through analytic continuation of the prime-power response. -/
theorem zeroCountingMeasure_from_continuedPrimePowers (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ContinuedPrimeReconstruction χ := by
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  exact zeroCountingMeasure_from_continuedPrimePowers_of_witness χ hp w

/-- The ordinary xi specialization uses the principal witness already constructed in AHVR. -/
theorem principal_zeroCountingMeasure_from_continuedPrimePowers :
    ContinuedPrimeReconstruction (1 : DirichletCharacter ℂ 1) :=
  zeroCountingMeasure_from_continuedPrimePowers_of_witness _
    DirichletCharacter.isPrimitive_one_level_one principal_character_ahvr

end AHVR
