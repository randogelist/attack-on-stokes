import Spine.Bridges.M9_1

/-! # M9.3 · FDSN_EXPLICIT_REGULAR_WITNESSES

Scope. Take n≥2 and a smooth bump β supported in (a,b)⊂(0,∞) with β(t₀)=1. Use zero pressure and
the zero initial state.

Registered identity. Tⁿ: f=(β′+4π²νβ)sin(2πx₂)e₁. ℝⁿ: u=βw, f=β′w−νβΔw+β²(w·∇)w. In both cases
N(u,0,f)=0.

Proof status in the dossier. Derived on the registered inputs. Manufactures regular forced
witnesses for n≥2. The arbitrary-dimensional spatial derivative identifications are paper
deductions; the copied curl statements are three-dimensional.

Dossier: endpoints/subspines/M9.3.md
-/

namespace AttackOnStokes.Bridges.M9_3

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  nu : ℝ
  shear : ℕ → X
  bump : ℕ → X
  lapBump : ℕ → X
  advBump : ℕ → X
  beta : ℝ → ℝ
  betaDt : ℝ → ℝ
  periodic : ℕ → (ℝ → X) → (ℝ → X) → Prop
  euclidean : ℕ → (ℝ → X) → (ℝ → X) → Prop

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ctx : Context X)

/-- A single shear solves the forced equation on every unit Tⁿ, n≥2. Inputs:
exists_normalized_time_bump. -/
def step1 : Prop :=
  ∀ n, 2 ≤ n → ctx.periodic n (fun t => ctx.beta t • ctx.shear n) (fun t => (ctx.betaDt t + 4 *
    Real.pi ^ 2 * ctx.nu * ctx.beta t) • ctx.shear n)

/-- A compact spatial bump gives a Euclidean solution for every n≥2. Inputs:
exists_normalized_time_bump, divergence_curl, hasCompactSupport_curl. -/
def step2 : Prop :=
  ∀ n, 2 ≤ n → ctx.euclidean n (fun t => ctx.beta t • ctx.bump n) (fun t => ctx.betaDt t • ctx.bump
    n - (ctx.nu * ctx.beta t) • ctx.lapBump n + ctx.beta t ^ 2 • ctx.advBump n)

/-- Both are nonzero global smooth witnesses from rest. Inputs: S1, S2. -/
def step3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let shearPath := fun t => ctx.beta t • ctx.shear n
    let bumpPath := fun t => ctx.beta t • ctx.bump n
    shearPath 0 = 0 ∧ (∃ t, shearPath t ≠ 0) ∧ bumpPath 0 = 0 ∧ (∃ t, bumpPath t ≠ 0)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M9_3
