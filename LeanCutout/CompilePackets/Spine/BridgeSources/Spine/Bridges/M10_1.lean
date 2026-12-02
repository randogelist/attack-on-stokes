import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Spine.Bridges.M4_2

/-! # M10.1 · FORCED_CRITICAL_DIRECTIONAL_ENERGY

Scope. On a smooth forced trajectory fix the homogeneous critical pivot H=Ḣˢ, V=Ḣˢ⁺¹, V′=Ḣˢ⁻¹,
s=d/2−1, ν>0. Calibrate ⟨Au,u⟩=‖u‖²_V, the nonlinear pairing and pressure removal.

Registered identity. 2Y′+2νZ−4Re⟨f,u⟩=λY and Y′+νZ/2≤ρY/2+2‖f‖²_{V′}/ν.

Proof status in the dossier. Derived on the registered inputs. The energy and Young calculation
closes once the physical continuum pivot and its chain rule are supplied. The cited Galerkin and
Leray declarations cover periodic three-dimensional modes.

Dossier: endpoints/subspines/M10.1.md
-/

namespace AttackOnStokes.Bridges.M10_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  nu : ℝ
  slab : Set ℝ
  energy : ℝ → ℝ
  energyDt : ℝ → ℝ
  diss : ℝ → ℝ
  transport : ℝ → ℝ
  pairing : ℝ → ℝ
  forceNorm : ℝ → ℝ
  rate : ℝ → ℝ
  positiveRate : ℝ → ℝ

variable (ctx : Context)

/-- The homogeneous pivot gives the directional energy on a physical trajectory. Inputs:
GalerkinSolution.criticalEnergy_balance, pressureFromTransport_recovery. -/
def step1 : Prop :=
  ∀ t ∈ ctx.slab, ctx.energyDt t / 2 = -ctx.nu * ctx.diss t - ctx.transport t + ctx.pairing t

/-- The directional rate removes exactly two copies of the nonlinear term. Inputs: S1,
complex_normSq_hasDerivAt. -/
def step2 : Prop :=
  ∀ t ∈ ctx.slab, ctx.rate t * ctx.energy t = -2 * ctx.nu * ctx.diss t - 4 * ctx.transport t

/-- The positive rate controls the forced energy inequality. Inputs: S2, critical_young_square. -/
def step3 : Prop :=
  ∀ t ∈ ctx.slab, ctx.energyDt t + ctx.nu * ctx.diss t / 2 ≤ ctx.positiveRate t * ctx.energy t / 2 +
    2 * ctx.forceNorm t ^ 2 / ctx.nu

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ t ∈ ctx.slab, 2 * ctx.energyDt t + 2 * ctx.nu * ctx.diss t - 4 * ctx.pairing t = ctx.rate t *
    ctx.energy t ∧ ctx.energyDt t + ctx.nu * ctx.diss t / 2 ≤ ctx.positiveRate t * ctx.energy t / 2
    + 2 * ctx.forceNorm t ^ 2 / ctx.nu

end

end AttackOnStokes.Bridges.M10_1

namespace AttackOnStokes.Bridges.M10_1

open scoped InnerProductSpace

variable {V F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On the smooth core of the homogeneous pivot, the Stokes pairing gives
the dissipation norm. The force is paired in the duality of V' with V. -/
structure EnergyPivot (V F H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  embed : V →ₗ[ℝ] H
  injective : Function.Injective embed
  duality : F →ₗ[ℝ] V →ₗ[ℝ] ℝ
  stokes : V →ₗ[ℝ] F
  convection : V →ₗ[ℝ] V →ₗ[ℝ] F
  stokes_pair : ∀ x, duality (stokes x) x = ‖x‖ ^ 2
  force_bound : ∀ f x, duality f x ≤ ‖f‖ * ‖x‖

variable (p : EnergyPivot V F H)

/-- The rate is tested in the direction normalized in H, with the zero
state assigned rate zero. -/
noncomputable def directionalRate (ν : ℝ) (x : V) : ℝ :=
  if ‖p.embed x‖ = 0 then 0 else
    let e := ‖p.embed x‖⁻¹ • x
    2 * p.duality (-(ν • p.stokes e) - p.convection x e - p.convection e x) e

theorem directionalRate_energy (ν : ℝ) (x : V) :
    directionalRate p ν x * ‖p.embed x‖ ^ 2 =
      -2 * ν * ‖x‖ ^ 2 - 4 * p.duality (p.convection x x) x := by
  by_cases hn : ‖p.embed x‖ = 0
  · have hx : x = 0 := p.injective ((norm_eq_zero.mp hn).trans (map_zero p.embed).symm)
    subst x
    simp [directionalRate]
  · simp [directionalRate, hn, map_smul, map_sub, map_neg, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, p.stokes_pair, smul_eq_mul]
    field_simp [hn]
    ring

noncomputable def energyContext (ν : ℝ) (slab : Set ℝ) (u : ℝ → V) (force : ℝ → F) : Context where
  nu := ν
  slab := slab
  energy t := ‖p.embed (u t)‖ ^ 2
  energyDt := deriv (fun t => ‖p.embed (u t)‖ ^ 2)
  diss t := ‖u t‖ ^ 2
  transport t := p.duality (p.convection (u t) (u t)) (u t)
  pairing t := p.duality (force t) (u t)
  forceNorm t := ‖force t‖
  rate t := directionalRate p ν (u t)
  positiveRate t := max (directionalRate p ν (u t)) 0

/-- Apply the smooth projected equation in the supplied homogeneous pivot.
The energy derivative is the derivative of the squared H norm, including at a zero state. -/
theorem directionalEnergy {ν : ℝ} (hν : 0 < ν) (slab : Set ℝ)
    (u : ℝ → V) (force : ℝ → F) (du : ℝ → H)
    (smooth : ∀ t ∈ slab, HasDerivAt (fun s => p.embed (u s)) (du t) t)
    (projected : ∀ t ∈ slab, ∀ w : V,
      ⟪p.embed w, du t⟫_ℝ = -ν * p.duality (p.stokes (u t)) w -
        p.duality (p.convection (u t) (u t)) w + p.duality (force t) w) :
    let c := energyContext p ν slab u force
    step1 c ∧ step2 c ∧ step3 c ∧ conclusion c := by
  let c := energyContext p ν slab u force
  have bal : step1 c := by
    intro t ht
    change deriv (fun s => ‖p.embed (u s)‖ ^ 2) t / 2 = _
    rw [(smooth t ht).norm_sq.deriv, projected t ht (u t), p.stokes_pair]
    dsimp [c, energyContext]
    ring
  have dir : step2 c := fun t _ => directionalRate_energy p ν (u t)
  have exactBal (t : ℝ) (ht : t ∈ slab) :
      2 * c.energyDt t + 2 * ν * c.diss t - 4 * c.pairing t = c.rate t * c.energy t := by
    have h := bal t ht
    have h' := dir t ht
    change c.energyDt t / 2 = -ν * c.diss t - c.transport t + c.pairing t at h
    change c.rate t * c.energy t = -2 * ν * c.diss t - 4 * c.transport t at h'
    linarith only [h, h']
  have bound : step3 c := by
    intro t ht
    have hbal := exactBal t ht
    have hρ : c.rate t * c.energy t ≤ c.positiveRate t * c.energy t :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hf := p.force_bound (force t) (u t)
    have hy : 2 * c.pairing t ≤ ν * c.diss t / 2 + 2 * c.forceNorm t ^ 2 / ν := by
      change 2 * p.duality (force t) (u t) ≤ ν * ‖u t‖ ^ 2 / 2 + 2 * ‖force t‖ ^ 2 / ν
      calc
        _ ≤ 2 * (‖force t‖ * ‖u t‖) := by linarith
        _ ≤ _ := by
          apply (mul_le_mul_iff_left₀ hν).mp
          field_simp [hν.ne']
          nlinarith only [sq_nonneg (ν * ‖u t‖ - 2 * ‖force t‖)]
    change c.energyDt t + ν * c.diss t / 2 ≤ _
    change 2 * c.pairing t ≤ ν * c.diss t / 2 + 2 * c.forceNorm t ^ 2 / c.nu at hy
    linarith only [hbal, hρ, hy]
  exact ⟨bal, dir, bound, fun t ht => ⟨exactBal t ht, bound t ht⟩⟩

end AttackOnStokes.Bridges.M10_1

#print axioms AttackOnStokes.Bridges.M10_1.directionalEnergy
