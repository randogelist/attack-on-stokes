import Spine.Bridges.Prelude

/-! # FDSN-PRODUCT · FDSN_COMPACT_TRANSVERSE_PRODUCT_OPERATORS_AND_ENERGY

Scope. Use a smooth pressure-form base solution with its own integrability, physical operators
and viscosity, product metric and product measure. Lift U(t,x,y)=(u(t,x),0), P(t,x,y)=p(t,x),
F(t,x,y)=(f(t,x),0). No singular seed, family theorem or dimension-dependent uniqueness is
needed.

Registered identity. N(U,P,F)=(N(u,p,f)∘pr₁,0), ‖U(t)‖₂²=V‖u(t)‖₂² and ∫‖∇U‖₂²=V∫‖∇u‖₂².

Proof status in the dossier. Derived on the registered inputs. The regular local sources supply
concrete 3D operators and a finite product measure. The cylinder/torus operator and physical
measure adapters are still required; competitor exclusion does not follow from these identities.

Dossier: endpoints/subspines/FDSN-PRODUCT.md
-/

namespace AttackOnStokes.Bridges.FDSN_PRODUCT

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (B L : Type*) where
  volumeFactor : ℝ
  lift : B → L
  energy : ℝ → B → ℝ
  dissipation : ℝ → B → ℝ
  liftEnergy : ℝ → L → ℝ
  liftDissipation : ℝ → L → ℝ
  residual : B → B
  liftResidual : L → L
  permitted : B → Prop
  cofinal : B → Prop
  liftPermitted : L → Prop
  liftCofinal : L → Prop

variable {B L : Type*} (ctx : Context B L)

/-- The lifted pressure-form residual is the zero-extended base residual. Inputs: divergence,
laplacian, convection, navierStokesResidual. -/
def step1 : Prop :=
  ∀ b, ctx.liftResidual (ctx.lift b) = ctx.lift (ctx.residual b)

/-- Kinetic energy and integrated dissipation acquire exactly the transverse volume. Inputs:
unitProductMeasure_probability, integral_unitCube_productMeasure. -/
def step2 : Prop :=
  ∀ t b, ctx.liftEnergy t (ctx.lift b) = ctx.volumeFactor * ctx.energy t b ∧ ctx.liftDissipation t
    (ctx.lift b) = ctx.volumeFactor * ctx.dissipation t b

/-- Force support and cofinal speed witnesses transfer through the product. -/
def step3 : Prop :=
  ∀ b, (ctx.permitted b → ctx.liftPermitted (ctx.lift b)) ∧ (ctx.cofinal b → ctx.liftCofinal
    (ctx.lift b))

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.FDSN_PRODUCT
