import Mathlib.Tactic.Abel
import Spine.Bridges.M9_1

/-! # M9.2 · FDSN_ADDITIVE_ACTION_AND_FIBRES

Scope. Fix p, ν and the initial trace. Let the permitted corrections form an additive space of
smooth zero-trace divergence-free fields. Record any support constraints on that space.

Registered identity. Tₖ∘Tₕ=Tₕ₊ₖ, T₀=Id, Tₕ⁻¹=T₋ₕ; fixed-pressure, fixed-residual states share an
orbit iff v−u is permitted.

Proof status in the dossier. Derived on the registered inputs. Freeness and transitivity on the
unrestricted compatible fibre follow algebraically. Neither the source definition nor this
argument identifies every orbit for a support-restricted subgroup or a fixed-force equation.

Dossier: endpoints/subspines/M9.2.md
-/

namespace AttackOnStokes.Bridges.M9_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X P : Type*) where
  increment : X → X → X
  permitted : X → Prop
  residual : X → P → X → X

variable {X P : Type*} [AddCommGroup X] (ctx : Context X P)

/-- The residual increments form an additive cocycle. Inputs: residualForce,
residualForce_zero_correction. -/
def step1 : Prop :=
  ∀ u h k, ctx.increment u (h + k) = ctx.increment u h + ctx.increment (u + h) k ∧ ctx.increment u 0
    = 0

/-- An orbit is exactly a fibre subject to the correction constraint. Inputs: S1. -/
def step2 : Prop :=
  ∀ u v p f g, (∃ h, ctx.permitted h ∧ v = u + h ∧ g = f + ctx.increment u h) ↔ ctx.residual v p g =
    ctx.residual u p f ∧ ctx.permitted (v - u)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx

end

open M9_1

/-- At fixed pressure the fibre and cocycle identities require only the
difference of the unforced operator and subtraction of the prescribed force. -/
theorem conclusionOfForceDifference {X P : Type*} [AddCommGroup X]
    (ctx : Context X P) (D : X → X) (pressure : P → X)
    (increment : ∀ u h, ctx.increment u h = D (u + h) - D u)
    (residual : ∀ u p f, ctx.residual u p f = D u + pressure p - f) : conclusion ctx := by
  constructor
  · intro u h k
    simp only [increment, add_assoc, add_zero, sub_self, and_true]
    abel
  · intro u v p f g
    simp only [increment, residual]
    constructor
    · rintro ⟨h, allowed, rfl, rfl⟩
      exact ⟨by abel, by simpa using allowed⟩
    · rintro ⟨eqn, allowed⟩
      refine ⟨v - u, allowed, by abel, ?_⟩
      rw [show u + (v - u) = v by abel]
      calc
        g = (D v + pressure p) - (D v + pressure p - g) := by abel
        _ = f + (D v - D u) := by rw [eqn]; abel

/-- The orbit relation for the smooth pressure-form Navier–Stokes operator
in any Cartesian dimension, with an arbitrary configured correction class. -/
theorem cartesianConclusion {d : ℕ} {P : Type*} (ν : ℝ) (grad : P → Field d)
    (permitted : Field d → Prop) :
    conclusion (⟨forceIncrement ν, permitted, fun u p f => differential ν u + grad p - f⟩ :
      Context (Field d) P) := by
  apply conclusionOfForceDifference _ (differential ν) grad _ (fun _ _ _ => rfl)
  intro u h
  change forceIncrement ν u h = differential ν (u + h) - differential ν u
  rw [differential_add]
  abel

open M9_1

variable {d : ℕ}

/-- An additive subgroup can impose solenoidality, support and trace restrictions.
Its action changes both velocity and force, keeping the pressure parameter fixed. -/
@[instance_reducible] noncomputable def correctionAction (ν : ℝ) (H : AddSubgroup (Field d)) : AddAction H (Field d × Field d) where
  vadd h x := (x.1 + h.val, x.2 + forceIncrement ν x.1 h.val)
  zero_vadd x := by
    obtain ⟨u, f⟩ := x
    have hz := (cartesianConclusion ν (spatialPressureGradient (d := d)) (· ∈ H)).1 u 0 0
    simpa using Prod.ext (add_zero u)
      (congrArg (fun c => f + c) hz.2 |>.trans (add_zero f))
  add_vadd h k x := by
    obtain ⟨u, f⟩ := x
    have hc := (cartesianConclusion ν (spatialPressureGradient (d := d)) (· ∈ H)).1 u k.val h.val
    change (u + (h.val + k.val), f + forceIncrement ν u (h.val + k.val)) =
      (u + k.val + h.val, f + forceIncrement ν u k.val + forceIncrement ν (u + k.val) h.val)
    rw [add_comm h.val k.val]
    have hh : forceIncrement ν u (k.val + h.val) = forceIncrement ν u k.val + forceIncrement ν (u + k.val) h.val := hc.1
    exact Prod.ext (add_assoc ..).symm (by dsimp only; rw [hh, add_assoc])

theorem correction_recovered (ν : ℝ) (H : AddSubgroup (Field d)) (h : H) (x : Field d × Field d) :
    ((correctionAction ν H).vadd h x).1 - x.1 = h.val := by
  change x.1 + h.val - x.1 = h.val
  abel

theorem action_trace (ν : ℝ) (H : AddSubgroup (Field d))
    (traceZero : ∀ h ∈ H, ∀ x, h.val (0, x) = 0) (h : H) (s : Field d × Field d) :
    ∀ x, ((correctionAction ν H).vadd h s).1.val (0, x) = s.1.val (0, x) := by
  intro x
  change s.1.val (0, x) + h.val.val (0, x) = _
  rw [traceZero h.val h.property x, add_zero]

theorem orbit_iff_same_residual (ν : ℝ) (H : AddSubgroup (Field d)) (p : Pressure d)
    (x y : Field d × Field d) :
    (∃ h : H, (correctionAction ν H).vadd h x = y) ↔
      differential ν y.1 + spatialPressureGradient p - y.2 =
        differential ν x.1 + spatialPressureGradient p - x.2 ∧ y.1 - x.1 ∈ H := by
  have fibre := (cartesianConclusion ν spatialPressureGradient (· ∈ H)).2 x.1 y.1 p x.2 y.2
  constructor
  · rintro ⟨h, rfl⟩
    exact fibre.mp ⟨h.val, h.property, rfl, rfl⟩
  · intro heq
    obtain ⟨h, hh, hv, hf⟩ := fibre.mpr heq
    exact ⟨⟨h, hh⟩, Prod.ext hv.symm hf.symm⟩

open M9_1

theorem periodicOrbit (ν : ℝ) {d : ℕ} (H : AddSubgroup (Field d))
    (hH : ∀ h ∈ H, PeriodicLift h) (h : H) (s : Field d × Field d)
    (hu : PeriodicLift s.1) (hf : PeriodicLift s.2) :
    PeriodicLift ((correctionAction ν H).vadd h s).1 ∧ PeriodicLift ((correctionAction ν H).vadd h s).2 :=
  corrected_force_periodic ν hu (hH _ h.property) hf

end AttackOnStokes.Bridges.M9_2
