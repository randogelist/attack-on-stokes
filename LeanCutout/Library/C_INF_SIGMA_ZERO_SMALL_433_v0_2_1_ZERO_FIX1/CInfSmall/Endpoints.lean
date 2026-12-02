import CInfSmall.Contracts
import PERIODIC_HHALF_L3_COMPONENT_COMPILER

/-!
Explicit analytic interfaces for the exact smooth-small physical root.
No field of AnalyticEndpoints is the small-data global regularity conclusion.
All fields remain unresolved analytic premises until separately instantiated.
-/

set_option autoImplicit false
set_option Elab.async true

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CInfSmall
noncomputable section

open H12CriticalTrilinearCompiler
open NSEPhysicalLpDataConstruction
open PeriodicStrongSliceToRawPhysicalFields
open PeriodicHhalfL3ComponentCompiler

structure MaximalFlow (ν : ℝ) (u0 : Field) where
  horizon : ℝ≥0∞
  horizon_pos : 0 < horizon
  u : Velocity
  p : Pressure
  initial : u 0 = u0
  classical : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < horizon →
    ClassicalOn ν u0 u p T
  maximal : ∀ (τ : ℝ≥0∞) (v : Velocity) (q : Pressure), horizon < τ →
    (∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ → ClassicalOn ν u0 v q T) →
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < horizon → v t = u t) → False

def MaximalFlow.Active {ν : ℝ} {u0 : Field}
    (F : MaximalFlow ν u0) (t : ℝ) : Prop :=
  0 ≤ t ∧ ENNReal.ofReal t < F.horizon

theorem MaximalFlow.active_of_mem_Icc {ν : ℝ} {u0 : Field}
    (F : MaximalFlow ν u0) {T t : ℝ}
    (hT : F.Active T) (ht : t ∈ Icc 0 T) : F.Active t :=
  ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hT.2⟩

def MaximalFlow.E {ν : ℝ} {u0 : Field} (F : MaximalFlow ν u0) : ℝ → ℝ :=
  fun t => criticalNorm (F.u t)

def MaximalFlow.D {ν : ℝ} {u0 : Field} (F : MaximalFlow ν u0) : ℝ → ℝ :=
  fun t => hNorm (3 / 2 : ℝ) (F.u t)

def MaximalFlow.serrinDensity {ν : ℝ} {u0 : Field}
    (F : MaximalFlow ν u0) : ℝ → ℝ :=
  fun t => l6Norm (F.u t) ^ 4

theorem MaximalFlow.E_nonneg {ν : ℝ} {u0 : Field}
    (F : MaximalFlow ν u0) (t : ℝ) : 0 ≤ F.E t := by
  exact Real.sqrt_nonneg _

theorem MaximalFlow.D_nonneg {ν : ℝ} {u0 : Field}
    (F : MaximalFlow ν u0) (t : ℝ) : 0 ≤ F.D t := by
  exact Real.sqrt_nonneg _

/-- Actual slice and PDE time-energy interface; in particular the Jacobian
and fractional derivative are identified with the supplied physical field. -/
structure PhysicalData {ν : ℝ} {u0 : Field} (F : MaximalFlow ν u0) where
  measure_eq : torusMeasure = (volume : Measure Torus)
  critical_membership : ∀ t, F.Active t →
    HasSobolevNorm (1 / 2 : ℝ) (F.u t)
  dissipation_membership : ∀ t, F.Active t →
    HasSobolevNorm (3 / 2 : ℝ) (F.u t)
  lambda_absolute_convergence : ∀ t, F.Active t →
    ∀ x : Torus, ∀ i : Fin 3,
      Summable (fun k : Frequency =>
        ‖(frequency k : ℂ) * fourierCoeff (F.u t) k i *
          UnitAddTorus.mFourier k x‖)
  L : ℝ → ℝ
  slice : ∀ t : ℝ, F.Active t → PeriodicStrongSlice
  velocity_eq : ∀ t ht, (slice t ht).u = F.u t
  lambda_eq : ∀ t ht, (slice t ht).w = lambdaField (F.u t)
  jacobian_eq : ∀ t ht x v,
    (slice t ht).J x v = ∑ j : Fin 3, (v j) • spatialDerivative j (F.u t) x
  E_continuous : ∀ T, F.Active T → ContinuousOn F.E (Icc 0 T)
  D_continuous : ∀ T, F.Active T → ContinuousOn F.D (Icc 0 T)
  L_continuous : ∀ T, F.Active T → ContinuousOn L (Icc 0 T)
  critical_derivative : ∀ T, F.Active T → ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s => F.E s ^ 2) (2 * L t) t
  energy_pairing : ∀ t (ht : F.Active t),
    L t + ν * F.D t ^ 2 ≤
      (physicalState (toRawPhysicalFields (slice t ht))
        (F.E t) (F.D t) (F.E_nonneg t) (F.D_nonneg t)).Iabs

def PhysicalData.state {ν : ℝ} {u0 : Field} {F : MaximalFlow ν u0}
    (P : PhysicalData F) (t : ℝ) (ht : F.Active t) : CriticalState :=
  physicalState (toRawPhysicalFields (P.slice t ht))
    (F.E t) (F.D t) (F.E_nonneg t) (F.D_nonneg t)

/-- Scalar periodic estimates and physical H^1 interpolation remain explicit.
The component compiler fixes the same C3 on every time slice. -/
structure SobolevData {ν : ℝ} {u0 : Field} {F : MaximalFlow ν u0}
    (P : PhysicalData F) (C3 C6 : ℝ) where
  scalar : ∀ t (ht : F.Active t), ScalarEndpointCertificate (P.state t ht)
  constant_eq : ∀ t ht, compiledConstant (scalar t ht) = C3
  l6_membership : ∀ t, F.Active t → MemLp (F.u t) 6 torusMeasure
  serrin_pointwise : ∀ t, F.Active t →
    F.serrinDensity t ≤ C6 ^ 4 * F.E t ^ 2 * F.D t ^ 2
  serrin_integrable : ∀ T, F.Active T →
    IntervalIntegrable F.serrinDensity volume 0 T

def FiniteSerrinControl {ν : ℝ} {u0 : Field} (F : MaximalFlow ν u0) : Prop :=
  (∀ t, F.Active t → MemLp (F.u t) 6 torusMeasure) ∧
  (∀ T, F.Active T → IntervalIntegrable F.serrinDensity volume 0 T) ∧
  (∃ Q : ℝ, ∀ T : ℝ, F.Active T →
    (∫ t in (0 : ℝ)..T, F.serrinDensity t) ≤ Q)

/-- Named, noncircular analytic premises. Local existence has no smallness
hypothesis; continuation and uniqueness consume a Serrin bound. -/
structure AnalyticEndpoints (C3 C6 : ℝ) where
  C3_pos : 0 < C3
  C6_pos : 0 < C6
  localExistence : ∀ (ν : ℝ) (u0 : Field), 0 < ν → SmoothDatum u0 →
    Nonempty (MaximalFlow ν u0)
  physical : ∀ {ν : ℝ} {u0 : Field}, 0 < ν → SmoothDatum u0 →
    (F : MaximalFlow ν u0) → PhysicalData F
  sobolev : ∀ {ν : ℝ} {u0 : Field}, 0 < ν → SmoothDatum u0 →
    (F : MaximalFlow ν u0) → (P : PhysicalData F) → SobolevData P C3 C6
  serrinContinuation : ∀ {ν : ℝ} {u0 : Field}, 0 < ν → SmoothDatum u0 →
    (F : MaximalFlow ν u0) → FiniteSerrinControl F → F.horizon = ⊤
  smoothTrace : ∀ {ν : ℝ} {u0 : Field}, 0 < ν → SmoothDatum u0 →
    (F : MaximalFlow ν u0) → F.horizon = ⊤ →
    StrongSobolevTrace F.u u0
  weakStrong : ∀ {ν : ℝ} {u0 : Field}, 0 < ν →
    (F : MaximalFlow ν u0) →
    GlobalEvolution ν u0 F.u F.p → StrongSobolevTrace F.u u0 →
    FiniteSerrinControl F → LHUnique ν u0 F.u

end
end CInfSmall
