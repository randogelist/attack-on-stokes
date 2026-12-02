import Spine.Bridges.M9_4T
import Spine.Bridges.M9_4R

/-! # M9.4 · FDSN_PINNED_R3_T3_SINGULAR_SEEDS

Scope. Use the pinned external R³/T³ candidate declarations at f9e8bc5 and preserve their
viscosity, zero datum, singular time one, forcing and competitor predicates.

Registered identity. At fixed ν>0: (∃ periodic witness with FDSN.Seed and periodic exclusion) ∧
(∃ R³ witness with FDSNR3.Seed and uniformly finite-energy exclusion).

Proof status in the dossier. Derived on the registered inputs. Both receiving implications are
derived on paper under the named adapters. A source theorem is available in each domain; neither
declaration by itself yields a new compiled joint receiver or a higher-dimensional exclusion.

Dossier: endpoints/subspines/M9.4.md
-/

namespace AttackOnStokes.Bridges.M9_4

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (P E : Type*) where
  torusSeed : ℝ → P → Prop
  periodicCompetitor : ℝ → P → Prop
  euclidSeed : ℝ → E → Prop
  finiteEnergyCompetitor : ℝ → E → Prop

variable {P E : Type*} (ctx : Context P E)

/-- The two exact source witnesses give separate native seed contracts at the same viscosity.
Inputs: periodic_corollary, theorem_1_1_with_dissipation, Seed, Seed. -/
def step1 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ p e, ctx.torusSeed nu p ∧ ¬ ctx.periodicCompetitor nu p ∧ ctx.euclidSeed nu e
    ∧ ¬ ctx.finiteEnergyCompetitor nu e

/-- Their outputs can be consumed independently. Inputs: S1. -/
def step2 : Prop :=
  ∀ nu : ℝ, 0 < nu → (∃ p, ctx.torusSeed nu p ∧ ¬ ctx.periodicCompetitor nu p) ∧ (∃ e,
    ctx.euclidSeed nu e ∧ ¬ ctx.finiteEnergyCompetitor nu e)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step2 ctx

end

end AttackOnStokes.Bridges.M9_4
