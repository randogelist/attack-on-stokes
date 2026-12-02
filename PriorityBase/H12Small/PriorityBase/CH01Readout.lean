import PriorityBase.CH01Data
import Spine.Bridges.CH01
import Spine.M07.RegularRepresentation

namespace AttackOnStokes.Bridges.CH01

open SingularClosure Set MeasureTheory
open scoped ENNReal

noncomputable section

abbrev Datum := CH01_DATA.SigmaDatum

/-- All restrictions of one copy of this record use the same critical solution. -/
structure EnergySolution (ν : ℝ) (a : Datum) where
  U : CriticalRegularSolution ν a.1
  stateLp : MemLp U.flow.threeHalfState 2 (volume.restrict (Ioi (0 : ℝ)))
  derivativeLp : MemLp U.flow.negativeHalfDerivative 2 (volume.restrict (Ioi (0 : ℝ)))

abbrev WindowCoeff (T : ℝ) := Ioc (0 : ℝ) T → FourierCoeff

/-- The registered periodic Stokes and response calibrations. Coordinates for
the linear residual and the signed quadratic term are given separately. The
positive-time coefficient identities use the physical torus Laplacian and the
native projected transport; none of the fields asserts a graph hit. -/
structure Calibration (ν T : ℝ) (X F : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup F] where
  lift : ∀ {a : Datum}, EnergySolution ν a → X
  coords : X →+ CriticalSobolev 1 × F
  coords_injective : Function.Injective coords
  coeff : F → WindowCoeff T
  coeff_injective : Function.Injective coeff
  heat : CriticalSobolev 1 → X
  coords_heat : ∀ a, coords (heat a) = (a, 0)
  Q : X →L[ℝ] (X →L[ℝ] X)
  trace_lift : ∀ {a : Datum} (u : EnergySolution ν a), (coords (lift u)).1 = u.U.critical 0
  residual_lift : ∀ {a : Datum} (u : EnergySolution ν a) (t : Ioc (0 : ℝ) T) k i,
    coeff (coords (lift u)).2 t k i =
      criticalCoeff (-1) (u.U.flow.negativeHalfDerivative t.1) k i +
      ((ν * (2 * Real.pi)^2 * (galerkinFreqSq k : ℝ) : ℝ) : ℂ) * (u.U.flow.state 0 t.1).val k i
  trace_duhamel : ∀ v w, (coords (Q v w)).1 = 0
  signed_duhamel : ∀ {a : Datum} (u : EnergySolution ν a) (t : Ioc (0 : ℝ) T) k i,
    coeff (coords (Q (lift u) (lift u))).2 t k i =
      -coefficientLeray k (fun j => divergenceTransportCoefficient k j
        (u.U.flow.state 0 t.1) (u.U.flow.state 0 t.1)) i
  smoothData : CriticalSobolev 1 → Prop
  smoothRef : X → Prop
  approximation : GGHRegularReferenceApproximation Q heat (fun x => (coords x).1) smoothData smoothRef

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [AddCommGroup F]

omit [CompleteSpace X] in
theorem graph_hit {ν T : ℝ} (C : Calibration ν T X F) {a : Datum} (u : EnergySolution ν a) :
    criticalDuhamelGraph C.Q (C.lift u) = C.heat a.1 := by
  apply C.coords_injective
  rw [criticalDuhamelGraph, map_sub, C.coords_heat]
  apply Prod.ext
  · change (C.coords (C.lift u)).1 - (C.coords _).1 = a.1
    rw [C.trace_lift, C.trace_duhamel, sub_zero, u.U.initial]
  · change (C.coords (C.lift u)).2 - (C.coords _).2 = 0
    apply sub_eq_zero.mpr
    apply C.coeff_injective
    funext t k i
    rw [C.residual_lift, C.signed_duhamel]
    rw [u.U.flow.negativeHalfDerivative_coeff t.1 t.2.1, u.U.flow.timeDerivative_fourierCoeff t.1 t.2.1]
    unfold fullFourierRhs
    ring

abbrev Pos := {r : ℝ // 0 < r}

abbrev Representative {ν : ℝ} (family : ∀ T : Pos, Calibration ν T.1 X F) (T : Pos) :=
  GGHRegularRepresentative (family T).Q (family T).heat (fun x => ((family T).coords x).1)
    (family T).smoothData (family T).smoothRef

/-- The public context asks for a total witness function, even outside the
strict source ball. Only an actual chart with the certified readout is admitted. -/
structure Witness {ν : ℝ} (family : ∀ T : Pos, Calibration ν T.1 X F) where
  datum : Datum
  horizon : Pos
  record : Option (EnergySolution ν datum × {w : Representative family horizon // w.readout = datum.1})

def Witness.readout {ν : ℝ} {family : ∀ T : Pos, Calibration ν T.1 X F} (z : Witness family) : Datum :=
  match z.record with
  | none => z.datum
  | some (_, w) => ⟨w.1.readout, by rw [w.2]; exact z.datum.2⟩

private def sourceSolution {ν : ℝ} (hν : 0 < ν) (a : Datum)
    (ha : criticalNonlinearConstant * ‖a.1‖ < ν) : EnergySolution ν a :=
  Classical.choice (show Nonempty (EnergySolution ν a) by
    obtain ⟨_, U, _, _, _, ⟨hW,_⟩, ⟨hV,_⟩, _⟩ :=
      NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL ν hν a.1 a.2 ha
    exact ⟨⟨U, hW, hV⟩⟩)

private def chooseRepresentative {ν : ℝ} (family : ∀ T : Pos, Calibration ν T.1 X F)
    (T : Pos) (a : Datum) (u : EnergySolution ν a) :
    {w : Representative family T // w.readout = a.1} :=
  let C := family T
  let h := GGH_REGULAR_REPRESENTATION_SURJ C.Q C.heat (fun x => (C.coords x).1)
    C.smoothData C.smoothRef C.approximation a.1 ⟨_, graph_hit C u⟩
  ⟨h.choose, h.choose_spec⟩

private def windowWitness {ν : ℝ} (hν : 0 < ν) (family : ∀ T : Pos, Calibration ν T.1 X F)
    (T : ℝ) (a : Datum) : Witness family := by
  classical
  let H : Pos := if h : 0 < T then ⟨T, h⟩ else ⟨1, by norm_num⟩
  exact if ha : criticalNonlinearConstant * ‖a.1‖ < ν then
    let u := sourceSolution hν a ha
    ⟨a, H, some (u, chooseRepresentative family H a u)⟩
  else ⟨a, H, none⟩

def calibratedContext {ν : ℝ} (hν : 0 < ν) (family : ∀ T : Pos, Calibration ν T.1 X F) :
    Context Datum (Witness family) where
  nu := ν
  nonlinear := criticalNonlinearConstant
  size a := ‖a.1‖
  trace := Witness.readout
  witness := windowWitness hν family
  inGraph T a z := z.horizon.1 = T ∧ z.datum = a ∧
    ∃ (u : EnergySolution ν z.datum), ∃ w, z.record = some (u,w) ∧
      ((family z.horizon).coords ((family z.horizon).lift u)).1 = a.1
  hit T a z := z.horizon.1 = T ∧ ∃ (u : EnergySolution ν z.datum), ∃ w, z.record = some (u,w) ∧
    criticalDuhamelGraph (family z.horizon).Q ((family z.horizon).lift u) = (family z.horizon).heat a.1
  strict T z := z.horizon.1 = T ∧ ∃ u, ∃ (w : {w : Representative family z.horizon // w.readout = z.datum.1}),
    z.record = some (u,w) ∧ StrictCriticalAdmission w.1.chart.beta
      ‖w.1.chart.response ((family z.horizon).heat w.1.readout -
        criticalDuhamelGraph (family z.horizon).Q w.1.chart.reference)‖

/-- The selected source solution depends on the datum and viscosity only; every
finite window uses its restriction. -/
theorem native_steps {ν : ℝ} (hν : 0 < ν) (family : ∀ T : Pos, Calibration ν T.1 X F) :
    step1 (calibratedContext hν family) ∧ step2 (calibratedContext hν family) ∧
      step3 (calibratedContext hν family) := by
  let ctx := calibratedContext hν family
  have details (a : Datum) (ha : criticalNonlinearConstant * ‖a.1‖ < ν) (T : ℝ) (hT : 0 < T) :
      ctx.inGraph T a (ctx.witness T a) ∧ ctx.hit T a (ctx.witness T a) ∧
      ctx.strict T (ctx.witness T a) ∧ ctx.trace (ctx.witness T a) = a := by
    let u := sourceSolution hν a ha
    let H : Pos := ⟨T,hT⟩
    let w := chooseRepresentative family H a u
    let z : Witness family := ⟨a,H,some (u,w)⟩
    have hz : ctx.witness T a = z := by
      change windowWitness hν family T a = z
      unfold windowWitness
      dsimp only
      rw [dif_pos hT, dif_pos ha]
    rw [hz]
    exact ⟨⟨rfl, rfl, u,w,rfl,((family H).trace_lift u).trans u.U.initial⟩,
      ⟨rfl,u,w,rfl,graph_hit (family H) u⟩, ⟨rfl,u,w,rfl,w.1.admitted⟩, Subtype.ext w.2⟩
  exact ⟨fun a ha T hT => (details a ha T hT).1, fun a ha T hT => (details a ha T hT).2.1,
    fun a ha T hT => (details a ha T hT).2.2⟩

theorem native_conclusion {ν : ℝ} (hν : 0 < ν) (family : ∀ T : Pos, Calibration ν T.1 X F) :
    conclusion (calibratedContext hν family) := by
  obtain ⟨graph, hit, strict⟩ := native_steps hν family
  exact ofSourceWitness _ graph hit strict

#print axioms graph_hit
#print axioms native_conclusion

end
end AttackOnStokes.Bridges.CH01
