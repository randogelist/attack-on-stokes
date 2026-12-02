import Spine.Bridges.M4_1
import Spine.Bridges.M4_3
import Spine.Bridges.M6_7

/-! # EH03 · GGH_ARITHMETIC_ESCAPE_EQUIVALENCE

Scope. Use actual finite-energy unforced graph hits in dimension n≥2, s=n/2−1, the inhomogeneous
Stokes norm and physical λ=4π²|ξ|². Along the admitted data approaching a nonzero endpoint a*,
assume strong L² convergence and the ordinary energy inequality from the initial trace.

Registered identity. Near a nonzero strong-L² endpoint, c/‖u‖²_X≤q_W≤C/‖u‖²_X; thus q_W→0 ⇔
‖u‖_X→∞.

Proof status in the dossier. Derived on the registered inputs. The upper bound uses the unforced
physical energy inequality on the same trajectory, and the positive lower bound uses the nonzero
initial trace. Local lattice, projection and energy anchors are periodic 3D inputs.

Dossier: endpoints/subspines/EH03.md
-/

namespace AttackOnStokes.Bridges.EH03

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  seq : ℕ → X
  negativeForcing : X → ℝ
  energyBound : X → ℝ
  numerator : X → ℝ
  charge : X → ℝ

variable {X : Type*} [NormedAddCommGroup X] (ctx : Context X)

/-- An energy solution controls the negative-order forcing numerator. Inputs:
summable_frequencyLatticePoint_inv_four. -/
def step1 : Prop :=
  ∀ n, ctx.negativeForcing (ctx.seq n) ≤ ctx.energyBound (ctx.seq n)

/-- Bound the full numerator on a bounded set of finite-energy inputs. Inputs: S1,
coefficientLeray_energy_le, CRITICAL_SMOOTH_NSE_ENERGY_IDENTITY. -/
def step2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, ctx.numerator (ctx.seq n) ≤ C

/-- A nonzero endpoint forces a lower bound from the initial trace. Inputs: S2,
datumFourierCoeff_tendsto_of_L2, criticalInitialPhysicalL2_norm_sq. -/
def step3 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in Filter.atTop, c₀ ≤ ctx.numerator (ctx.seq n)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ n in Filter.atTop, lo / ‖ctx.seq n‖ ^ 2 ≤ ctx.charge (ctx.seq n) ∧
    ctx.charge (ctx.seq n) ≤ hi / ‖ctx.seq n‖ ^ 2) ∧ (Filter.Tendsto (fun n => ctx.charge (ctx.seq
    n)) Filter.atTop (nhds 0) ↔ Filter.Tendsto (fun n => ‖ctx.seq n‖) Filter.atTop Filter.atTop)

end

end AttackOnStokes.Bridges.EH03
