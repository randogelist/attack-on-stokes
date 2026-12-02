import Spine.Bridges.M4_3
import Spine.Bridges.M6_4

/-! # DU01 · GGH_MISSING_DATUM_FIRST_OBSTRUCTION

Scope. Let D be open at fixed horizon and let A≠0 be smooth with A∉D. Assume native small-data
admission on an initial segment tA, 0≤t<δ. In calibrated quadratic coordinates the zero
reference gives such a segment from 4‖Q‖ t‖EA‖<1.

Registered identity. A∉D_T, A≠0 ⇒ ∃λ_*∈(0,1], [0,λ_*)A⊂D_T and λ_*A∉D_T.

Proof status in the dossier. Derived on the registered inputs. This locates the first missing
point from a specified nonadmitted datum at fixed horizon. Neither the scalar pullback nor the
contraction constructs such a datum.

Dossier: endpoints/subspines/DU01.md
-/

namespace AttackOnStokes.Bridges.DU01

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A : Type*) where
  admitted : Set A
  scale : ℝ → A → A
  zeroDatum : A
  logRightEndpoint : A → ℝ → Prop

variable {A : Type*} (ctx : Context A)

/-- A specified missing nonzero datum A forces a first obstruction on the segment from 0 to A.
Inputs: IsClosed.preimage_of_continuous, exists_fixedPoint_of_controlled. -/
def step1 : Prop :=
  ∀ a, a ≠ ctx.zeroDatum → a ∉ ctx.admitted → ∃ r ∈ Set.Ioc (0 : ℝ) 1, (∀ s ∈ Set.Ico (0 : ℝ) r,
    ctx.scale s a ∈ ctx.admitted) ∧ ctx.scale r a ∉ ctx.admitted

/-- This point is the finite right endpoint of the initial admitted log-amplitude component. Inputs:
S1. -/
def step2 : Prop :=
  ∀ a r, 0 < r → (∀ s ∈ Set.Ico (0 : ℝ) r, ctx.scale s a ∈ ctx.admitted) → ctx.scale r a ∉
    ctx.admitted → ctx.logRightEndpoint a (Real.log r)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ a, a ≠ ctx.zeroDatum → a ∉ ctx.admitted → ∃ r ∈ Set.Ioc (0 : ℝ) 1, (∀ s ∈ Set.Ico (0 : ℝ) r,
    ctx.scale s a ∈ ctx.admitted) ∧ ctx.scale r a ∉ ctx.admitted ∧ ctx.logRightEndpoint a (Real.log
    r)

theorem ofFirstMissing (firstPoint : step1 ctx) (endpoint : step2 ctx) : conclusion ctx := by
  intro a hn ha
  obtain ⟨r, hr, before, missing⟩ := firstPoint a hn ha
  exact ⟨r, hr, before, missing, endpoint a r hr.1 before missing⟩

end

end AttackOnStokes.Bridges.DU01
