import Spine.Bridges.M4_5T
import Spine.Bridges.M4_5R

/-! # M4.5 · GGH_SMOOTH_CORE_CALIBRATION

Scope. Use the onto linear Stokes graph from M4.1. On the periodic 3D critical spaces the
imported coefficient isometry sends Sobolev norm to a weighted ℓ² norm. On the general domain
use its calibrated Fourier counterpart.

Registered identity. For each smooth a, the closure in X_T of {v smooth : tr(v)=a} equals {u∈X_T
: tr(u)=a}; the unrestricted smooth reference core is dense in X_T.

Proof status in the dossier. Derived on the registered inputs. This is density of smooth
physical Stokes reference paths in their ambient graph and smooth trace fibers. It supplies no
density assertion restricted to nonlinear unforced solutions.

Dossier: endpoints/subspines/M4.5.md
-/

namespace AttackOnStokes.Bridges.M4_5

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) where
  smoothData : Set A
  smoothForce : Set F
  smoothPath : Set X
  trace : X → A
  solve : A → F → X
  nu : ℝ

variable {A F X : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F] [NormedAddCommGroup X] (ctx : Context A F X)

/-- The product of the two independently constructed smooth coordinate cores is dense on each
domain. Inputs: criticalSobolevCutoff_tendsto, real_schwartz_dense_at_real. -/
def step1 : Prop :=
  Dense ctx.smoothData ∧ Dense ctx.smoothForce

/-- The actual Stokes inverse carries this density to reference paths with the correct trace.
Inputs: S1, synthesis_smooth, fourierIntegralInv_heatGaussian. -/
def step2 : Prop :=
  Dense ctx.smoothPath ∧ (∀ a ∈ ctx.smoothData, ∀ f ∈ ctx.smoothForce, ctx.solve a f ∈
    ctx.smoothPath ∧ ctx.trace (ctx.solve a f) = a)

/-- The smooth references with any fixed smooth datum a are dense in that entire trace fiber.
Inputs: S2, physical_moment_summable, field_coeff. -/
def step3 : Prop :=
  ∀ a ∈ ctx.smoothData, closure {u | u ∈ ctx.smoothPath ∧ ctx.trace u = a} = {u | ctx.trace u = a}

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

open Set Filter

section StokesCoordinates
variable {A F X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Initial trace and forcing coordinates of one calibrated linear Stokes graph. -/
def graphContext (ν : ℝ) (e : X ≃L[ℝ] A × F) (S : Set A) (C : Set F) (P : Set X) :
    Context A F X := ⟨S, C, P, fun u => (e u).1, fun a f => e.symm (a,f), ν⟩

/-- Approximate the two coordinates independently in their weighted norms. A
smooth initial datum can be held fixed in every term of the approximation. -/
theorem ofStokesCoordinates (ν : ℝ) (e : X ≃L[ℝ] A × F) (S : Set A) (C : Set F) (P : Set X)
    (dataDense : Dense S) (forceDense : Dense C)
    (smooth : ∀ a ∈ S, ∀ f ∈ C, e.symm (a,f) ∈ P)
    (metric : ∀ u : X, ‖u‖^2 = ‖(e u).1‖^2 + ‖(e u).2‖^2 / ν) :
    conclusion (graphContext ν e S C P) ∧
    ∀ a b : A, ∀ f g : F, ‖e.symm (a,f) - e.symm (b,g)‖^2 =
      ‖a-b‖^2 + ‖f-g‖^2 / ν := by
  have coordMap : MapsTo e.symm (S ×ˢ C) P := fun ⟨a,f⟩ h => smooth a h.1 f h.2
  have pd : Dense P := by
    intro u
    simpa only [e.symm_apply_apply] using
      coordMap.closure e.symm.continuous ((dataDense.prod forceDense) (e u))
  refine ⟨⟨⟨dataDense,forceDense⟩,⟨pd,?_⟩,?_⟩,?_⟩
  · intro a ha f hf
    exact ⟨smooth a ha f hf, congrArg Prod.fst (e.apply_symm_apply (a,f))⟩
  · intro a ha
    apply Subset.antisymm
    · exact closure_minimal (fun _ hx => hx.2) (isClosed_eq (continuous_fst.comp e.continuous) continuous_const)
    · intro u hu
      have tr : (e u).1 = a := hu
      have fixed : MapsTo (fun f => e.symm (a,f)) C
          {v | v ∈ P ∧ (e v).1 = a} := fun f hf =>
        ⟨smooth a ha f hf, congrArg Prod.fst (e.apply_symm_apply (a,f))⟩
      have h := fixed.closure (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
        (forceDense (e u).2)
      change u ∈ closure {v | v ∈ P ∧ (e v).1 = a}
      simpa only [← tr, Prod.mk.eta, e.symm_apply_apply] using h
  · intro a b f g
    simpa only [map_sub,ContinuousLinearEquiv.apply_symm_apply,Prod.fst_sub,Prod.snd_sub] using
      metric (e.symm (a,f) - e.symm (b,g))

end StokesCoordinates

end

end AttackOnStokes.Bridges.M4_5
