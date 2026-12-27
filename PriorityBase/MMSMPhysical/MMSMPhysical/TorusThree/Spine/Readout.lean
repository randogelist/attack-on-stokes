import MeasuremanPeriodicData
import MMSMPhysical.Spine.Carrier
import MMSMPhysical.CXCore.Spine.Synthesis
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! The smooth periodic code and the physical jet topology.
The readout keeps the actual field. Its continuity follows from convergence
of finite Fourier jet maps on the Polish code space. -/

noncomputable section
open Filter Measureman UnitAddTorus
open AttackOnStokes.Bridges.D2_TORUS
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TorusThree.Fourier
open CXCore

private abbrev Smooth3 := ↥(periodicSmoothData 3)

private def readLinear : Smooth3 →ₗ[ℝ] Data threeTorus where
  toFun a := (⟨a.val.1, admissible_of_periodicSmoothData a⟩ : TorusCore 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def fieldProjection : Smooth3 →L[ℝ] C(Torus 3, ModifiedNSE.Periodic.Space 3) where
  toFun a := a.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val

private def component (i : Fin 3) : Smooth3 →L[ℝ] C(Torus 3, ℂ) :=
  let L : ModifiedNSE.Periodic.Space 3 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  (ContinuousLinearMap.compLeftContinuous (R := ℝ) (Torus 3) L).comp fieldProjection

private def jetTerm (w : List (Fin 3)) (i : Fin 3) (k : Frequency 3) :
    Smooth3 →L[ℝ] C(Torus 3, ℂ) :=
  let L := (ContinuousLinearMap.toSpanSingleton ℂ (mFourier k)).comp
    (multiplier w k • haarCoefficient k)
  (L.restrictScalars ℝ).comp (component i)

private theorem jetTerm_apply (w : List (Fin 3)) (i : Fin 3)
    (k : Frequency 3) (a : Smooth3) :
    jetTerm w i k a =
      derived w (fun l => ModifiedNSE.Physical.coeff a.val.1 l i) k • mFourier k := by
  exact congrArg (fun z : ℂ => (multiplier w k * z) • mFourier k)
    (haarCoefficient_eq k (component i a))

private theorem jetContinuous (w : List (Fin 3)) (i : Fin 3) :
    Continuous (fun a : Smooth3 => jetMap (d := 3) (readLinear a) w i) := by
  let G (s : Finset (Frequency 3)) := ∑ k ∈ s, jetTerm w i k
  let J (a : Smooth3) := jetMap (d := 3) (readLinear a) w i
  have h : Tendsto (fun s a => G s a) atTop (𝓝 J) := by
    apply tendsto_pi_nhds.mpr
    intro a
    let c (k : Frequency 3) := ModifiedNSE.Physical.coeff a.val.1 k i
    have hc : Summable (fun k => ‖derived w c k‖) :=
      derived_summable w (fun m =>
        (physical_constrained (admissible_of_periodicSmoothData a)).1 m i)
    have hs : Summable (fun k => derived w c k • mFourier k) :=
      Summable.of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hc)
    change Tendsto (fun s : Finset (Frequency 3) => (∑ k ∈ s, jetTerm w i k) a)
      atTop (𝓝 (wave (derived w c)))
    simp only [ContinuousLinearMap.sum_apply, jetTerm_apply]
    exact hs.hasSum
  letI : UniformSpace Smooth3 := IsTopologicalAddGroup.rightUniformSpace Smooth3
  letI : IsUniformAddGroup Smooth3 := isUniformAddGroup_of_addCommGroup
  exact (continuousLinearMapOfTendsto G h).continuous

/-- The field stored by the original code, read in the native topology. -/
def readData : (periodicSmoothData 3) →L[ℝ] Data threeTorus where
  toLinearMap := readLinear
  cont := by
    let J (v : Data threeTorus) := fun w i => jetMap (d := 3) v w i
    have hJ : Topology.IsInducing J := ⟨rfl⟩
    apply hJ.continuous_iff.mpr
    exact continuous_pi fun w => continuous_pi fun i => jetContinuous w i

theorem readData_field (a : periodicSmoothData 3) :
    periodicInput (d := 3) (readData a) = a.val.1 := rfl

theorem readData_surjective : Function.Surjective readData := by
  intro v
  obtain ⟨a, ha, _⟩ := existsUnique_periodicSmoothData
    (periodicInput (d := 3) v) (periodic_admissible (d := 3) v)
  refine ⟨a, ?_⟩
  change (readData a : TorusCore 3) = (v : TorusCore 3)
  exact Subtype.ext ha

end MMSMPhysical.TorusThree.Fourier
end
