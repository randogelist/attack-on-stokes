import Spine.Bridges.BilinearMidpoint
import Spine.Bridges.M4_2
import Spine.Bridges.GraphTranslation
import Spine.Bridges.GraphReadout
import Spine.Bridges.FourierPressure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace AttackOnStokes.Bridges.PhysicalGraph

open MeasureTheory Set FourierPressure
open scoped ENNReal InnerProductSpace ContDiff Topology
noncomputable section

variable {A F X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

def heat (S : X ≃L[ℝ] A × F) : A →L[ℝ] X := S.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ A F)

theorem exactHit (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) {u : X} {a : A}
    (hit : u-M4_2.signedDuhamel S B u u = heat S a) :
    (S u).1 = a ∧ (S u).2 + B u u = 0 := by
  have h := congrArg S hit
  change S (u - M4_2.signedDuhamel S B u u) = S (S.symm (a,0)) at h
  rw [map_sub,M4_2.signedDuhamel_forcing,S.apply_symm_apply] at h
  exact ⟨by simpa using congrArg Prod.fst h,by simpa using congrArg Prod.snd h⟩

/-- The change of a quadratic graph is its differential at the midpoint. -/
theorem midpointDifference (Q : X →L[ℝ] X →L[ℝ] X) (u v : X) :
    let z := (1 / 2 : ℝ) • (u + v)
    u - v - (Q z (u - v) + Q (u - v) z) = (u - Q u u) - (v - Q v v) := by
  let z := (1 / 2 : ℝ) • (u + v)
  have half_sum (x : X) : (1 / 2 : ℝ) • (x + x) = x := by
    rw [smul_add, ← add_smul, add_halves, one_smul]
  have cancel (a b : X) (h : a + a = b + b) : a = b :=
    (half_sum a).symm.trans ((congrArg (fun x : X => (1 / 2 : ℝ) • x) h).trans (half_sum b))
  have midpoint : z + z = u + v := (smul_add _ _ _).symm.trans (half_sum (u + v))
  have diagonal := BilinearMidpoint.diagonal_sub (fun x y => Q x y)
    (fun a b t => by rw [map_add, add_apply]) (fun t a b => (Q t).map_add a b)
    cancel u v z midpoint
  change u - v - (Q z (u - v) + Q (u - v) z) = _
  rw [diagonal, sub_sub_sub_comm]

/-- Injectivity follows at the actual midpoint and requires a left
inverse there. No global existence of nonlinear solutions enters. -/
theorem graphInjective (Q : X →L[ℝ] X →L[ℝ] X)
    (inj : ∀ u, Function.Injective (M4_2.differential Q u)) :
    Function.Injective (fun u => u-Q u u) := by
  intro u v h
  let z := (1/2 : ℝ) • (u+v)
  have he : M4_2.differential Q z (u-v) = (u-Q u u) - (v-Q v v) := by
    exact midpointDifference Q u v
  change u - Q u u = v - Q v v at h
  rw [h,sub_self] at he
  exact sub_eq_zero.mp (inj z (he.trans (map_zero _).symm))

/-- Calibrate the actual Fourier readout of projected forcing at the
native Stokes graph. Its tensor is computed from the velocity, using the
normalized Fourier character; the pressure is then constructed explicitly
at every frequency, with weighted L² control on spacetime. -/
theorem physicalExactHit {n : ℕ} {P Ω : Type*} [MeasurableSpace P] [MeasurableSpace Ω]
    (spatial : Measure P) (position : P → Vec n) (μ : Measure Ω)
    (wave : Ω → Vec n) (time : Ω → ℝ) (vel : X → ℝ → P → Vec n)
    (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F)
    (read : F →ₗ[ℝ] (Ω →ₘ[μ] CVec n)) (u : X) (a : A)
    (hit : u-M4_2.signedDuhamel S B u u = heat S a) (w : Ω → ℝ)
    (hmk : StronglyMeasurable (fun k => complexify (wave k)))
    (hw : StronglyMeasurable w)
    (hmA : StronglyMeasurable (fun k => tensorCoefficient spatial position (vel u (time k)) (wave k)))
    (hprod : MemLp (fun k => w k * ‖tensorCoefficient spatial position (vel u (time k)) (wave k)‖) 2 μ)
    (proj : ∀ᵐ k ∂μ, read (B u u) k = leray (complexify (wave k))
      (divTensor (complexify (wave k)) (tensorCoefficient spatial position (vel u (time k)) (wave k)))) :
    let k := fun z => complexify (wave z)
    let tensor := fun z => tensorCoefficient spatial position (vel u (time z)) (wave z)
    let p := fun z => pressure (k z) (tensor z)
    (S u).1 = a ∧ (∀ z, k z = 0 → p z = 0) ∧
      MemLp (fun z => (w z : ℂ) * p z) 2 μ ∧
      ∀ᵐ z ∂μ, read (S u).2 z + divTensor (k z) (tensor z) + grad (k z) (p z) = 0 := by
  obtain ⟨tr,res⟩ := exactHit S B hit
  let tensor := fun z => tensorCoefficient spatial position (vel u (time z)) (wave z)
  refine ⟨tr,fun z hz => by dsimp at hz ⊢; rw [hz,pressure_zero],weighted_pressure_memLp hmk hmA hw hprod,?_⟩
  have h := congrArg read res
  rw [map_add,map_zero] at h
  have h' : (fun k => read (S u).2 k + read (B u u) k) =ᵐ[μ] (0 : Ω → CVec n) := by
    exact (AEEqFun.coeFn_add _ _).symm.trans ((Filter.EventuallyEq.of_eq (congrArg (fun z : Ω →ₘ[μ] CVec n => (z : Ω → CVec n)) h)).trans AEEqFun.coeFn_zero)
  filter_upwards [proj,h'] with k hproj hz
  apply physicalEquation
  rw [← hproj]
  exact hz

section SmoothTrajectory
variable [CompleteSpace X] {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup K] [NormedSpace ℂ K] {d : ℕ}

def spatialOrder (k : Fin d → Ω → ℂ) (C : X →L[ℝ] Lp K 2 μ) (u : X) (j : ℕ) :=
  MemLp (fun z => (Real.sqrt (∑ i, ‖k i z‖^2))^j • C u z) 2 μ

/-- On a calibrated native high-order scale the trace is continuous at
each weighted level. The remaining fields describe Fourier translation,
the physical weak primitive and the usual high-order spatial evaluation.
None of the fields asserts smoothness of a graph hit. -/
structure Scale (E : ℕ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (P Y : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) (s T : ℝ)
    (k : Fin d → Ω → ℂ) (C : X →L[ℝ] Lp K 2 μ) (velocity : X → ℝ → P → Y) where
  state : X → ∀ i, ℝ → E i
  traceLevel : ℕ → ℕ
  traceContinuous : ∀ u i, spatialOrder k C u (traceLevel i) → ContinuousOn (state u i) (Icc s T)
  loss : ℕ
  linearRhs : ∀ i, E (i+loss) →L[ℝ] E i
  transportRhs : ∀ i, E (i+loss) →L[ℝ] E (i+loss) →L[ℝ] E i
  primitive : ∀ i, F →ₗ[ℝ] (ℝ → E i)
  evolution : ∀ u, (∀ j, spatialOrder k C u j) → ∀ i t, t ∈ Icc s T →
    state u i t = state u i s + (∫ τ in s..t, linearRhs i (state u (i+loss) τ) +
      transportRhs i (state u (i+loss) τ) (state u (i+loss) τ)) +
      primitive i ((S u).2 + B u u) t
  evalLevel : ℕ → ℕ
  eval : ∀ j, P → E (evalLevel j) →L[ℝ] Y
  evalSmooth : ∀ j : ℕ, ContDiff ℝ j (eval j)
  represents : ∀ u, (∀ i, spatialOrder k C u i) → ∀ j t, t ∈ Icc s T →
    ∀ x, eval j x (state u (evalLevel j) t) = velocity u t x

omit [CompleteSpace X] in
/-- Higher spatial orders in the native graph yield joint smoothness by
the projected time primitive and finite-loss Sobolev evaluation. -/
theorem Scale.smoothOfOrders {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s T : ℝ} (hsT : s < T)
    {S : X ≃L[ℝ] A × F} {B : X →L[ℝ] X →L[ℝ] F} {u : X} {a : A}
    (hit : u-M4_2.signedDuhamel S B u u = heat S a)
    {C : X →L[ℝ] Lp K 2 μ} {k : Fin d → Ω → ℂ}
    {velocity : X → ℝ → P → Y} (cal : Scale E P Y S B s T k C velocity)
    (high : ∀ j, spatialOrder k C u j) :
    ContDiffOn ℝ ∞ (fun z : ℝ × P => velocity u z.1 z.2) (Icc s T ×ˢ univ) := by
  have contState i := cal.traceContinuous u i (high _)
  let rhs := fun i (x : E (i+cal.loss)) => cal.linearRhs i x + cal.transportRhs i x x
  have sr i : ContDiff ℝ ∞ (rhs i) := by dsimp [rhs]; fun_prop
  have ode i := GraphReadout.derivativeOfZeroResidual hsT (cal.state u i)
    (fun t => rhs i (cal.state u (i+cal.loss) t)) ((sr i).continuous.comp_continuousOn (contState _))
    _ (exactHit S B hit).2 (cal.primitive i) (by simp) (cal.evolution u high i)
  exact GraphReadout.jointReadout _ _ (GraphReadout.timeBootstrap hsT (cal.state u) cal.loss rhs sr contState ode)
    _ cal.evalLevel cal.eval cal.evalSmooth (cal.represents u high)

/-- Fixed physical Fourier readout on the time-frequency domain. The
force map acts in measurable equivalence classes, allowing negative
Sobolev powers at low or high frequencies. -/
structure PressureReadout (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) (velocity : X → ℝ → Vec n → Vec n) where
  spatial : Measure (Vec n)
  wave : Ω → Vec n
  time : Ω → ℝ
  forcing : F →ₗ[ℝ] (Ω →ₘ[μ] CVec n)
  weight : Ω → ℝ
  waveMeas : StronglyMeasurable (fun z => complexify (wave z))
  weightMeas : StronglyMeasurable weight
  tensorMeas : ∀ u, StronglyMeasurable (fun z => tensorCoefficient spatial id (velocity u (time z)) (wave z))
  tensorBound : ∀ u, MemLp (fun z => weight z * ‖tensorCoefficient spatial id (velocity u (time z)) (wave z)‖) 2 μ
  projectedConvection : ∀ u, ∀ᵐ z ∂μ, forcing (B u u) z = leray (complexify (wave z)) (divTensor
    (complexify (wave z)) (tensorCoefficient spatial id (velocity u (time z)) (wave z)))

def PressureReadout.equation {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : X ≃L[ℝ] A × F} {B : X →L[ℝ] X →L[ℝ] F} {velocity : X → ℝ → Vec n → Vec n}
    (c : PressureReadout n μ S B velocity) (u : X) : Prop :=
  let k := fun z => complexify (c.wave z)
  let tensor := fun z => tensorCoefficient c.spatial id (velocity u (c.time z)) (c.wave z)
  let p := fun z => pressure (k z) (tensor z)
  (∀ z, k z = 0 → p z = 0) ∧ MemLp (fun z => (c.weight z : ℂ) * p z) 2 μ ∧
    ∀ᵐ z ∂μ, c.forcing (S u).2 z + divTensor (k z) (tensor z) + grad (k z) (p z) = 0

omit [CompleteSpace X] in
theorem PressureReadout.atHit {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : X ≃L[ℝ] A × F} {B : X →L[ℝ] X →L[ℝ] F} {velocity : X → ℝ → Vec n → Vec n}
    (c : PressureReadout n μ S B velocity) {u : X} {a : A} (hit : u-M4_2.signedDuhamel S B u u = heat S a) :
    c.equation u :=
  (physicalExactHit c.spatial id μ c.wave c.time velocity S B c.forcing u a hit c.weight c.waveMeas
    c.weightMeas (c.tensorMeas u) (c.tensorBound u) (c.projectedConvection u)).2

/-- Translation is applied to actual Fourier readouts in each spatial
direction. The coordinate may combine Stokes trace and forcing blocks. -/
structure Translation {d : ℕ} {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup K] [NormedSpace ℂ K] (k : Fin d → Ω → ℂ) (C : X →L[ℝ] Lp K 2 μ)
    (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) where
  path : Fin d → ℝ → X → X
  datum : Fin d → ℝ → A → A
  pathZero : ∀ i u, path i 0 u = u
  datumZero : ∀ i a, datum i 0 a = a
  pathContinuous : ∀ i u, ContinuousAt (fun h => path i h u) 0
  graphEquivariant : ∀ i h u, let Q := M4_2.signedDuhamel S B
    path i h u - Q (path i h u) (path i h u) = path i h (u-Q u u)
  heatEquivariant : ∀ i h a, path i h (heat S a) = heat S (datum i h a)
  frequencyMeas : ∀ i, Measurable (k i)
  phase : ∀ i h u, ⇑(C (path i h u)) =ᵐ[μ] fun ξ => Complex.exp ((h : ℂ)*k i ξ) • C u ξ

def Translation.dataOrder {k : Fin d → Ω → ℂ} {C : X →L[ℝ] Lp K 2 μ} {S : X ≃L[ℝ] A × F}
    {B : X →L[ℝ] X →L[ℝ] F} (tr : Translation k C S B) (a : A) (m : ℕ) : Prop :=
  ∀ i, ContDiffAt ℝ m (fun h => tr.datum i h a) 0

theorem Translation.gain {k : Fin d → Ω → ℂ} {C : X →L[ℝ] Lp K 2 μ} {S : X ≃L[ℝ] A × F}
    {B : X →L[ℝ] X →L[ℝ] F} (tr : Translation k C S B) {u : X} {a : A}
    (hit : u-M4_2.signedDuhamel S B u u = heat S a) (L : X ≃L[ℝ] X)
    (linear : ∀ v, L v = M4_2.differential (M4_2.signedDuhamel S B) u v)
    (j : ℕ) (smooth : tr.dataOrder a j) : spatialOrder k C u j :=
  GraphTranslation.graphSobolevLift _ _ u a hit L linear tr.path tr.datum (fun i => tr.pathZero i u)
    (fun i => tr.datumZero i a) (fun i => tr.pathContinuous i u) (fun i h => tr.graphEquivariant i h u)
    (fun i h => tr.heatEquivariant i h a) j smooth C k tr.frequencyMeas (fun i h => tr.phase i h u)

end SmoothTrajectory
end
end AttackOnStokes.Bridges.PhysicalGraph

#print axioms AttackOnStokes.Bridges.PhysicalGraph.physicalExactHit
