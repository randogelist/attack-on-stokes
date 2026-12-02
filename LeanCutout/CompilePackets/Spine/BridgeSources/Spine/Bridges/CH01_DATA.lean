import Spine.Bridges.Prelude

/-! # CH01-DATA · Import the periodic three-dimensional critical solution

Scope. At ν>0 take a real mean-zero solenoidal T³ datum with C_NL‖a‖Ḣ^(1/2)<ν, in the source
normalization.

Registered identity. δ=ν−C_NL μ>0, U(0)=a, ∫‖U‖²Ḣ³ᐟ²≤μ²/(2δ), ∫‖Uₜ‖²Ḣ⁻¹ᐟ²≤(ν+C_tr μ)²μ²/(2δ),
μ=‖a‖Ḣ¹ᐟ².

Proof status in the dossier. Derived on the registered inputs. Both budgets and the strong trace
are supplied for one physical periodic 3D solution. The consumer still needs its Bochner/graph
identification to use this extraction as a GGH input.

Dossier: endpoints/subspines/CH01-DATA.md
-/

namespace AttackOnStokes.Bridges.CH01_DATA

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  nu : ℝ
  nonlinear : ℝ
  transport : ℝ
  size : A → ℝ
  trace : X → A
  physical : X → Prop
  lerayHopf : X → Prop
  projected : X → Prop
  diss : ℝ → X → ℝ
  timeDerivative : ℝ → X → ℝ
  strongTrace : X → A → Prop
  sourceFor : A → X → Prop

variable {A X : Type*} (ctx : Context A X)

/-- One global source witness carries the initial trace, physical equation and Leray–Hopf claims.
Inputs: NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL, CriticalRegularSolution. -/
def step1 : Prop :=
  ∀ a, ctx.nonlinear * ctx.size a < ctx.nu → ∃ u, ctx.sourceFor a u ∧ ctx.trace u = a ∧ ctx.physical
    u ∧ ctx.lerayHopf u

/-- The global source budgets bound each finite restriction of the same state and derivative.
Inputs: S1, NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL, criticalDissipationBudget,
criticalTimeDerivativeBudget. -/
def step2 : Prop :=
  ∀ a u, ctx.sourceFor a u → ctx.physical u → ctx.lerayHopf u → ctx.trace u = a → ctx.nonlinear *
    ctx.size a < ctx.nu → ∀ T : ℝ, 0 < T → ctx.diss T u ≤ ctx.size a ^ 2 / (2 * (ctx.nu -
    ctx.nonlinear * ctx.size a)) ∧ ctx.timeDerivative T u ≤ (ctx.nu + ctx.transport * ctx.size a) ^
    2 * ctx.size a ^ 2 / (2 * (ctx.nu - ctx.nonlinear * ctx.size a))

/-- The trace and projected equation can be read in homogeneous periodic coordinates. Inputs: S2,
CriticalPositiveSobolevFlow.threeHalfState_physical_coeff,
CriticalPositiveSobolevFlow.negativeHalfDerivative_coeff, criticalFrequencyWeight_sq_of_ne_zero,
CriticalPositiveSobolevFlow.physical_equation, CriticalRegularSolution. -/
def step3 : Prop :=
  ∀ a u, ctx.sourceFor a u → ctx.physical u → ctx.lerayHopf u → ctx.trace u = a → ctx.strongTrace u
    a ∧ ctx.projected u

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ a, ctx.nonlinear * ctx.size a < ctx.nu → ∃ u, ctx.sourceFor a u ∧ ctx.trace u = a ∧ ctx.physical
    u ∧ ctx.lerayHopf u ∧ ctx.strongTrace u a ∧ ctx.projected u ∧ ∀ T : ℝ, 0 < T → ctx.diss T u ≤
    ctx.size a ^ 2 / (2 * (ctx.nu - ctx.nonlinear * ctx.size a)) ∧ ctx.timeDerivative T u ≤ (ctx.nu
    + ctx.transport * ctx.size a) ^ 2 * ctx.size a ^ 2 / (2 * (ctx.nu - ctx.nonlinear * ctx.size a))

theorem ofSourceBudgets (source : step1 ctx) (budgets : step2 ctx) (readout : step3 ctx) :
    conclusion ctx := by
  intro a ha
  obtain ⟨u, hsource, htrace, hphys, hlh⟩ := source a ha
  obtain ⟨hstrong, hproj⟩ := readout a u hsource hphys hlh htrace
  exact ⟨u, hsource, htrace, hphys, hlh, hstrong, hproj, budgets a u hsource hphys hlh htrace ha⟩

end

end AttackOnStokes.Bridges.CH01_DATA
