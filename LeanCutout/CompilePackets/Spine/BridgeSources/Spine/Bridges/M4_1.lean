import Spine.Bridges.M4_1T
import Spine.Bridges.M4_1R

/-! # M4.1 · GGH_NATIVE_STOKES_HILBERT

Scope. Fix ν,T>0, s=n/2−1 and real solenoidal data (a,f) in H^s × L²_t H^(s−1). Use the physical
multiplier λ of −Δ. Start with smooth Fourier cutoffs and smooth time forcing. The scalar source
requires a differentiable primitive.

Registered identity. S_ν:X_T^s → H^s_σ⊕L²_tH^(s−1)_σ is onto, and
‖u‖²_G=‖u(0)‖²_s+ν⁻¹‖u′+νAu‖²_(L²H^(s−1)).

Proof status in the dossier. Derived on the registered inputs. The result is isometric for the
pullback metric. The frozen intersection metric only inherits bounded isomorphism;
metric-dependent adjoints and Gram constants need calibration.

Dossier: endpoints/subspines/M4.1.md
-/

namespace AttackOnStokes.Bridges.M4_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) where
  nu : ℝ
  coords : X → A × F
  solve : A → F → X
  graphSq : X → ℝ
  dataSq : A → ℝ
  forceSq : F → ℝ
  nativeNorm : X → ℝ
  safeNorm : X → ℝ

variable {A F X : Type*} (ctx : Context A F X)

/-- Stokes initial data and forcing determine every native trajectory on each finite physical
horizon. Inputs: periodicGalerkinRhs, fourierIntegralInv_heatGaussian. -/
def step1 : Prop :=
  (∀ a f, ctx.coords (ctx.solve a f) = (a, f)) ∧ (∀ u, ctx.solve (ctx.coords u).1 (ctx.coords u).2 =
    u)

/-- The graph is a Hilbert space in the pulled-back weighted metric and carries the usual
intersection topology. Inputs: S1, criticalSobolevRepr, CRITICAL_HHALF_STRONG_TRACE. -/
def step2 : Prop :=
  ∀ a f, ctx.graphSq (ctx.solve a f) = ctx.dataSq a + ctx.forceSq f / ctx.nu

/-- The result also gives a bounded isomorphism in the frozen safe-order metric. Inputs: S2. -/
def step3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u, ctx.nativeNorm u ≤ C * ctx.safeNorm u ∧ ctx.safeNorm u ≤ C * ctx.nativeNorm
    u

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M4_1
