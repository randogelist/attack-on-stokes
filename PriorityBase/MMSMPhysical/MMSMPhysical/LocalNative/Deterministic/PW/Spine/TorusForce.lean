import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusPressure
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Derivative
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Constraints

/-! The static periodic multiplier identity is shared by both directions
of the comparison. It has no time variable and no solution assumption. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

open CXCore.HeatKernel Band

def TorusForce (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) : Prop :=
  ∀ z ∈ (lattice d).smoothCore, ∀ w ∈ (lattice d).smoothCore,
    twice (lattice d) w = timeRHS (TP d hd) ν z →
    ∀ (x : Periodic.Torus d) (i : Fin d),
      torusVelocity w x i +
        (∑ j, torusVelocity z x j *
          Periodic.coordinateDerivative (fun y => torusVelocity z y i) j x) +
        Periodic.coordinateDerivative (torusPressure (torusVelocity z)) i x =
        ν.val * ∑ j, Periodic.coordinateDerivative (fun y =>
          Periodic.coordinateDerivative (fun a => torusVelocity z a i) j y) j x

theorem torus_static_rate (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    {x : (lattice d).X} (hx : x ∈ (lattice d).smoothCore) :
    ∃ w ∈ (lattice d).smoothCore, twice (lattice d) w = timeRHS (TP d hd) ν x := by
  obtain ⟨v,h,e,_⟩ := spatialRate (TP d hd) ν hd (Translation.periodic_wave d)
    (s := 0) (T := 0) (z := fun _ => x) (fun _ _ => hx)
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  exact ⟨v 0,h 0 h₀,band_ext (e 0 h₀)⟩

theorem pressure_smooth_lift (hd : 2 ≤ d) {z : (lattice d).X}
    (hz : z ∈ (lattice d).smoothCore) :
    ContDiff ℝ ∞ (fun x : Periodic.Space d =>
      torusPressure (torusVelocity z) (Periodic.quotientPoint x)) := by
  have hc : (lattice d).higher (d+1) z ∈ (lattice d).smoothCore := by
    intro m
    refine ⟨(lattice d).higher (m+(d+1)) z, ?_⟩
    filter_upwards [higher_spec (lattice d) hz (m+(d+1)),
      higher_spec (lattice d) hz (d+1)] with k h h'
    rw [h, Chart.higherRaw, Chart.higherRaw, h', Chart.higherRaw, smul_smul, pow_add]
  have hs := (smoothSeed (TP d hd) _ hc).comp (Orbit.coords d).contDiff
  have e : (fun x : Periodic.Space d =>
      torusPressure (torusVelocity z) (Periodic.quotientPoint x)) =
      fun x : Periodic.Space d =>
        let y := Translation.op (TP d hd) (Orbit.coords d x) ((lattice d).higher (d+1) z)
        torusPair d y y := funext fun x => (torusPair_spec hd hz x).symm
  rw [e]
  exact ((torusPair d).contDiff.comp hs).clm_apply hs

def torusEval (d : ℕ) : (lattice d).X →L[ℝ] Periodic.Space d where
  toFun z := WithLp.toLp 2 fun i => TorusEvaluation.extract i z
  map_add' u v := by
    apply PiLp.ext
    intro i
    exact map_add (TorusEvaluation.extract i) u v
  map_smul' c z := by
    apply PiLp.ext
    intro i
    exact map_smul (TorusEvaluation.extract i) c z
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun i => (TorusEvaluation.extract i).continuous)

theorem torus_velocity_slab (hd : 2 ≤ d) {s T : ℝ} {z : ℝ → (lattice d).X}
    (hz : SmoothSlab (lattice d) s T z) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Periodic.Space d =>
      torusVelocity (z w.1) (Periodic.quotientPoint w.2)) {w | w.1 ∈ tailSet s T} := by
  apply ((torusEval d).contDiff.comp_contDiffOn
    (Orbit.smooth_lifted (TP d hd) (d+1) hz)).congr
  intro w hw
  apply Eq.symm
  apply PiLp.ext
  exact TorusEvaluation.extract_spec hd (hz.1 _ (tail_mem hw)) w.2

theorem torus_pressure_slab (hd : 2 ≤ d) {s T : ℝ} {z : ℝ → (lattice d).X}
    (hz : SmoothSlab (lattice d) s T z) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Periodic.Space d =>
      torusPressure (torusVelocity (z w.1)) (Periodic.quotientPoint w.2))
      {w | w.1 ∈ tailSet s T} := by
  have hc := Orbit.smooth_lifted (TP d hd) (d+1) hz
  apply (((torusPair d).contDiff.comp_contDiffOn hc).clm_apply hc).congr
  exact fun w hw => (torusPair_spec hd (hz.1 _ (tail_mem hw)) w.2).symm

theorem torusTests (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    (h : TorusForce d hd ν) : TorusTests (TP d hd) ν where
  velocity := fun _ _ _ hz => torus_velocity_slab hd hz
  pressure := fun _ _ _ hz => torus_pressure_slab hd hz
  zero := fun z _ => torusMean (torusVelocity z)
  equation := by
    intro s T z hz t ht hs y i
    obtain ⟨x,rfl⟩ := TorusEvaluation.surj y
    have hc := hz.1 t (tail_mem ht)
    obtain ⟨w,hw,he⟩ := torus_static_rate hd ν hc
    let L := (TorusEvaluation.extract i).comp (Translation.op (TP d hd) (Orbit.coords d x))
    have ev := eval_derivative hz ht hs hw he (d+1) L
      (fun a => torusVelocity a (Periodic.quotientPoint x) i)
      (fun _ ha => TorusEvaluation.extract_spec hd ha x i)
    change derivWithin (fun r => torusVelocity (z r) (Periodic.quotientPoint x) i)
      (Ici 0) t = torusVelocity w (Periodic.quotientPoint x) i at ev
    rw [ev]
    exact h _ hc w hw he _ i

end MMSMPhysical.LocalNative.Deterministic.PW
end
