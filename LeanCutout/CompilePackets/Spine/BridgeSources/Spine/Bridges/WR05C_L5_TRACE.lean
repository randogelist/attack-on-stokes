import Spine.Bridges.WR05C_L1

/-! # WR05C-L5-TRACE · Strong trace for the native Hilbert triple

Scope. Use the common spectral triple with m≥1 and ν,T>0. The input trajectory and derivative
are given without a PDE solution.

Registered identity. sup_t‖z(t)‖_s² ≤ T⁻¹‖z‖²_(L²H^s)+2‖z′‖_(L²H^(s−1))‖z‖_(L²H^(s+1)).

Proof status in the dossier. Derived on the registered inputs. Existence and uniqueness of the
strong H^s trace for the native weak-derivative intersection precede solving Stokes. The
imported strong trace is periodic 3D and takes a compatible coefficient evolution as input.

Dossier: endpoints/subspines/WR05C-L5-TRACE.md
-/

namespace AttackOnStokes.Bridges.WR05C_L5_TRACE

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  horizon : ℝ
  centralSq : ℝ
  lowerDt : ℝ
  upper : ℝ
  cutoff : ℕ → ℝ → X
  absolutelyContinuousOnSlab : (ℝ → X) → Prop
  represents : (ℝ → X) → Prop
  representative : ℝ → X

variable {X : Type*} [NormedAddCommGroup X] (ctx : Context X)

/-- Each bounded spectral cutoff of an intersection trajectory has an absolutely continuous H^s
representative. Inputs: criticalTracePrimitive_absolutelyContinuous. -/
def step1 : Prop :=
  ∀ n, ctx.absolutelyContinuousOnSlab (ctx.cutoff n)

/-- The band estimates control the entire closed time interval. Inputs: S1,
CRITICAL_FINITE_FOURIER_BAND_TRACE_BOUND. -/
def step2 : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ‖ctx.representative t‖ ^ 2 ≤ ctx.centralSq / ctx.horizon + 2 *
    ctx.lowerDt * ctx.upper

/-- The limit is the unique continuous representative and evaluation is bounded. Inputs: S2,
CRITICAL_HHALF_STRONG_TRACE, criticalSobolevCutoff_tendsto. -/
def step3 : Prop :=
  ContinuousOn ctx.representative (Set.Icc (0 : ℝ) ctx.horizon) ∧ ctx.represents ctx.representative
    ∧ ∀ v, ContinuousOn v (Set.Icc (0 : ℝ) ctx.horizon) → ctx.represents v → Set.EqOn v
    ctx.representative (Set.Icc (0 : ℝ) ctx.horizon)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (ContinuousOn ctx.representative (Set.Icc (0 : ℝ) ctx.horizon) ∧ ctx.represents
    ctx.representative) ∧ ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ‖ctx.representative t‖ ^ 2 ≤
    ctx.centralSq / ctx.horizon + 2 * ctx.lowerDt * ctx.upper

end

end AttackOnStokes.Bridges.WR05C_L5_TRACE
