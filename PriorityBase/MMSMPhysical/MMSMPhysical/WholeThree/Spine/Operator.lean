import MMSMPhysical.TorusThree.main
import MMSMPhysical.WholeThree.Spine.Cell
import EmporerAllDimensions.Spine.DomainReduction
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A continuous linear map from the native periodic data to the real
solenoidal Schwartz kernel. Its range contains a dense span. No inverse
or intertwining of the two evolutions is asserted. -/

noncomputable section
open Filter AttackOnStokes.Bridges.DomainFrechetIsomorphism
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.WholeThree
open CXCore

local instance : TopologicalSpace rapidSpace := rapidTopology

private abbrev Coeff := lp (fun _ : ℕ => ℝ) 1

private def coordinates : Data threeTorus ≃L[ℝ] rapidSpace :=
  EmporerAllDimensions.DomainReduction.torusRapid 3 (by decide)

private def levelZero : rapidSpace →L[ℝ] Coeff where
  toFun b := rapidLevel b 0
  map_add' a b := by
    ext j
    change rapidWeight 0 j • (a.val j + b.val j) = _
    exact smul_add _ _ _
  map_smul' c a := by
    ext j
    change rapidWeight 0 j • (c • a.val j) = c • (rapidWeight 0 j • a.val j)
    exact smul_comm _ _ _
  cont := by
    have hi : Topology.IsInducing rapidLevel := ⟨rfl⟩
    exact (continuous_apply (0 : ℕ)).comp hi.continuous

private abbrev geom := nativeGeometry dataComplete threeWhole
private abbrev modes := geom.rapid

private theorem series (a : Coeff) :
    HasSum (fun j : ℕ => a j • modes.mode j) (modes.synthesize (fun j => a j)) := by
  apply modes.converges (fun j => a j)
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (modes.nonneg j) (abs_nonneg _)) ?_
    (modes.summable.mul_right ‖a‖)
  intro j
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) a j)
    (modes.nonneg j)

/-- The finite sums are continuous on the Banach space ℓ¹. The pointwise
limit is continuous by Banach–Steinhaus in the whole-space jet topology. -/
private def synth : Coeff →L[ℝ] Data threeWhole := by
  letI : IsTopologicalAddGroup (Data threeWhole) := geom.generates.topologicalAddGroup
  letI : ContinuousSMul ℝ (Data threeWhole) := geom.generates.continuousSMul
  letI : UniformSpace (Data threeWhole) :=
    IsTopologicalAddGroup.rightUniformSpace (Data threeWhole)
  letI : IsUniformAddGroup (Data threeWhole) := isUniformAddGroup_of_addCommGroup
  letI : T2Space (Data threeWhole) := dataT2 threeWhole
  letI : PolynormableSpace ℝ (Data threeWhole) := geom.generates.toPolynormableSpace
  let term (j : ℕ) : Coeff →L[ℝ] Data threeWhole :=
    (ContinuousLinearMap.toSpanSingleton ℝ (modes.mode j)).comp
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 j)
  let G (s : Finset ℕ) := ∑ j ∈ s, term j
  let S (a : Coeff) := modes.synthesize (fun j => a j)
  have h : Tendsto (fun s a => G s a) atTop (𝓝 S) := by
    apply tendsto_pi_nhds.mpr
    intro a
    change Tendsto (fun s : Finset ℕ => (∑ j ∈ s, term j) a) atTop (𝓝 (S a))
    simp only [ContinuousLinearMap.sum_apply]
    exact series a
  exact continuousLinearMapOfTendsto G h

/-- Rapid periodic coordinates followed by synthesis of native Schwartz modes. -/
def operator : Data threeTorus →L[ℝ] Data threeWhole :=
  synth.comp (levelZero.comp coordinates.toContinuousLinearMap)

private theorem operator_coordinates (b : rapidSpace) :
    operator (coordinates.symm b) = ∑' j : ℕ, b.val j • modes.mode j := by
  change synth (levelZero (coordinates (coordinates.symm b))) = _
  rw [coordinates.apply_symm_apply]
  change (∑' j : ℕ, (rapidWeight 0 j • b.val j) • modes.mode j) = _
  simp only [rapidWeight, pow_zero, one_smul]

private theorem mode_mem (j : ℕ) : modes.mode j ∈ operator.toLinearMap.range := by
  let b : rapidSpace := ⟨fun k => if k = j then 1 else 0, by
    change RapidCondition (fun k => if k = j then 1 else 0)
    intro m
    apply summable_of_ne_finset_zero (s := {j})
    intro k hk
    have h : k ≠ j := by simpa using hk
    simp [h]⟩
  refine ⟨coordinates.symm b, ?_⟩
  change operator (coordinates.symm b) = _
  rw [operator_coordinates]
  letI : T2Space (Data threeWhole) := dataT2 threeWhole
  rw [tsum_eq_single j]
  · simp [b]
  · intro k hk
    simp [b, hk]

theorem operator_dense : DenseRange operator := by
  have h : Submodule.span ℝ (Set.range modes.mode) ≤ operator.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact mode_mem j
  exact modes.dense.mono (fun _ hx => h hx)

end MMSMPhysical.WholeThree
end
