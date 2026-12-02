import Spine.Bridges.CH01_DATA
import Spine.Bridges.M4_1T
import Spine.Bridges.M4_2T
import Spine.Bridges.M4_5T

/-! # CH01 · GGH_H12_SIGMA_ZERO_SMALL_INCLUSION

Scope. On the unit three-torus let a be real, mean-zero and solenoidal with C_NL‖a‖_Ḣ¹ᐟ²<ν. Use
the same global SmallH12 solution U at every finite T. Invoke only the periodic critical
instances of M4.1, M4.2 and M4.5.

Registered identity. C_NL‖a‖Ḣ¹ᐟ²<ν ⇒ ∀T>0 ∃w_T strictly admitted, π(w_T)=a; equivalently the
original source ball is contained in ⋂_{T>0}G_{ν,T}.

Proof status in the dossier. Derived on the registered inputs. The ordinary unit-T³ solution and
its global budgets have a local source. The calibrated periodic graph, two-sided response,
density and strict representative are the additional registered analytical inputs to this paper
implication.

Dossier: endpoints/subspines/CH01.md
-/

namespace AttackOnStokes.Bridges.CH01

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A W : Type*) where
  nu : ℝ
  nonlinear : ℝ
  size : A → ℝ
  witness : ℝ → A → W
  strict : ℝ → W → Prop
  trace : W → A
  inGraph : ℝ → A → W → Prop
  hit : ℝ → A → W → Prop

variable {A W : Type*} (ctx : Context A W)

/-- The imported periodic solution is a critical Stokes graph element on every [0,T]. Inputs:
NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL, criticalSobolev_norm_sq,
criticalFrequencyWeight_sq_of_ne_zero. -/
def step1 : Prop :=
  ∀ a, ctx.nonlinear * ctx.size a < ctx.nu → ∀ T : ℝ, 0 < T → ctx.inGraph T a (ctx.witness T a)

/-- This graph element hits the heat image of the original datum. Inputs: S1,
CriticalRegularSolution, CriticalPositiveSobolevFlow.physical_equation,
CriticalPositiveSobolevFlow.negativeHalfDerivative_coeff. -/
def step2 : Prop :=
  ∀ a, ctx.nonlinear * ctx.size a < ctx.nu → ∀ T : ℝ, 0 < T → ctx.hit T a (ctx.witness T a)

/-- Each finite horizon admits a strict chart with exact critical readout. Inputs: S2. -/
def step3 : Prop :=
  ∀ a, ctx.nonlinear * ctx.size a < ctx.nu → ∀ T : ℝ, 0 < T → ctx.strict T (ctx.witness T a) ∧
    ctx.trace (ctx.witness T a) = a

/-- The entire original SmallH12 ball lies in the all-horizon readout, on these periodic inputs.
Inputs: S3, NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL. -/
def step4 : Prop :=
  ∀ a, ctx.nonlinear * ctx.size a < ctx.nu → ∀ T : ℝ, 0 < T → ∃ w, ctx.strict T w ∧ ctx.trace w = a

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ a, ctx.nonlinear * ctx.size a < ctx.nu → ∀ T : ℝ, 0 < T →
    ∃ w, ctx.inGraph T a w ∧ ctx.hit T a w ∧ ctx.strict T w ∧ ctx.trace w = a

theorem ofSourceWitness (hgraph : step1 ctx) (hhit : step2 ctx) (hread : step3 ctx) :
    conclusion ctx := by
  intro a ha T hT
  exact ⟨ctx.witness T a, hgraph a ha T hT, hhit a ha T hT, hread a ha T hT⟩

end

end AttackOnStokes.Bridges.CH01
