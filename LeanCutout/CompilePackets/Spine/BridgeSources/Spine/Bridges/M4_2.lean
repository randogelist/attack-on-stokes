import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic
import Spine.Bridges.M4_2T
import Spine.Bridges.M4_2R

/-! # M4.2 · GGH_NATIVE_DUHAMEL_RESPONSE

Scope. Use the linear Stokes realization at fixed T. Put V=H^(s+1/2), K_u=Q(u,·)+Q(·,u), where Q
is the signed symmetric retarded Stokes image of the projected convection. Use orthogonal time
cuts in initial/forcing coordinates, carrying the trace in the first block.

Registered identity. S_ν F(u)=(u(0),u′+νAu+B(u,u)), L_u=DF(u)=I−2Q(u,·), and L_uR_u=R_uL_u=I
with ‖R_u‖≤Γ(R) for ‖u‖≤R.

Proof status in the dossier. Derived on the registered inputs. The sources implement selected
spatial pieces. The domain response derivations supply bounded two-sided differential inverses
on finite horizons. Neither bounded-layer control nor the inverse function theorem establishes
global nonlinear surjectivity.

Dossier: endpoints/subspines/M4.2.md
-/

namespace AttackOnStokes.Bridges.M4_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  linear : X → X →L[ℝ] X
  inverse : X → X →L[ℝ] X
  ballBound : ℝ → ℝ
  trace : X → A
  graph : X → X
  coords : X → A × F
  derivative : X → F
  viscous : X → F
  convection : X → F
  quadratic : X → X → X
  safeNorm : X → ℝ

variable {A F X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Add F] (ctx : Context A F X)

/-- The response differentiates the ordinary projected NSE graph with its physical sign. Inputs:
periodicGalerkinRhs, leray_recovery, norm_rieszSymbol_le. -/
def step1 : Prop :=
  (∀ u, HasFDerivAt ctx.graph (ctx.linear u) u) ∧
  ∀ u v, ctx.coords (ctx.graph u) = (ctx.trace u, ctx.derivative u + ctx.viscous u + ctx.convection
    u) ∧ ctx.linear u v = v - (2 : ℝ) • ctx.quadratic u v

/-- The domain inverses give a map-wide derivative isomorphism and a bounded-layer quantitative
estimate. Inputs: S1. -/
def step2 : Prop :=
  (∀ u v, ctx.linear u (ctx.inverse u v) = v ∧ ctx.inverse u (ctx.linear u v) = v) ∧ (∀ R : ℝ, 0 ≤ R
    → ∀ u, ‖u‖ ≤ R → ‖ctx.inverse u‖ ≤ ctx.ballBound R)

/-- There is a separate safe-order adapter to the original graph and its Hilbert metrics. Inputs:
S2, SOBOLEV_DIVERGENCE_PRODUCT_NORM_BOUND. -/
def step3 : Prop :=
  ∀ u, ∃ C : ℝ, ∀ v, ctx.safeNorm (ctx.inverse u v) ≤ C * ctx.safeNorm v

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M4_2

namespace AttackOnStokes.Bridges.M4_2

open ContinuousLinearMap
noncomputable section

variable {A F X Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Force the actual Stokes inverse with zero initial trace, and use the
minus sign of the physical projected transport. -/
def signedDuhamel (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) :
    X →L[ℝ] X →L[ℝ] X :=
  ((compL ℝ X F X) (-(S.symm.toContinuousLinearMap.comp (inr ℝ A F)))).comp B

theorem signedDuhamel_forcing (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) (u v : X) :
    S (signedDuhamel S B u v) = (0,-B u v) := by
  change S (-(S.symm (0,B u v))) = _
  rw [map_neg,S.apply_symm_apply]
  simp

def differential (Q : X →L[ℝ] X →L[ℝ] X) (u : X) : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - (Q u + Q.flip u)

def responseContext (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F)
    (dt visc : X →L[ℝ] F) (R : X → X →L[ℝ] X) (bound : ℝ → ℝ) (safe : X ≃L[ℝ] Y) :
    Context A F X where
  linear := differential (signedDuhamel S B)
  inverse := R
  ballBound := bound
  trace u := (S u).1
  graph u := u - signedDuhamel S B u u
  coords := S
  derivative := dt
  viscous := visc
  convection u := B u u
  quadratic u v := signedDuhamel S B u v
  safeNorm u := ‖safe u‖

/-- Using the registered domain inverse, differentiate the actual signed
symmetrized graph. The native derivative has inverse R ∘ S⁻¹ in Stokes
coordinates. Both norms of the frozen metric change appear explicitly. -/
theorem signedGraphAssembly (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F)
    (sym : ∀ u v, B u v = B v u) (dt visc : X →L[ℝ] F)
    (physical : ∀ u, (S u).2 = dt u + visc u) (R : X → X →L[ℝ] X)
    (bound : ℝ → ℝ) (safe : X ≃L[ℝ] Y)
    (right : ∀ u v, differential (signedDuhamel S B) u (R u v) = v)
    (left : ∀ u v, R u (differential (signedDuhamel S B) u v) = v)
    (bounded : ∀ M, 0 ≤ M → ∀ u, ‖u‖ ≤ M → ‖R u‖ ≤ bound M) :
    let c := responseContext S B dt visc R bound safe
    conclusion c ∧
      (∀ u, HasFDerivAt (fun v => S (c.graph v)) (S.toContinuousLinearMap.comp (c.linear u)) u) ∧
      (∀ u, let I := (R u).comp S.symm.toContinuousLinearMap
        (∀ y, (S.toContinuousLinearMap.comp (c.linear u)) (I y) = y) ∧
        ∀ x, I ((S.toContinuousLinearMap.comp (c.linear u)) x) = x) := by
  let Q := signedDuhamel S B
  let c := responseContext S B dt visc R bound safe
  have der (u : X) : HasFDerivAt c.graph (c.linear u) u := by
    have d := (hasFDerivAt_id (𝕜 := ℝ) u)
    convert d.sub (Q.hasFDerivAt_of_bilinear d d) using 1 <;> rfl
  have qsym (u v : X) : Q u v = Q v u := by
    change -(S.symm (0,B u v)) = -(S.symm (0,B v u))
    rw [sym u v]
  refine ⟨⟨⟨der,?_⟩,⟨fun u v => ⟨right u v,left u v⟩,bounded⟩,?_⟩,?_,?_⟩
  · intro u v
    constructor
    · change S (u - signedDuhamel S B u u) = _
      rw [map_sub,signedDuhamel_forcing]
      exact Prod.ext (sub_zero _) (by change (S u).2 - -B u u = dt u + visc u + B u u; rw [physical,sub_neg_eq_add])
    · change v - (Q u v + Q v u) = v - (2 : ℝ) • Q u v
      rw [qsym v u,two_smul]
  · intro u
    refine ⟨‖(safe : X →L[ℝ] Y)‖ * ‖R u‖ * ‖(safe.symm : Y →L[ℝ] X)‖,?_⟩
    intro x
    have h := (safe : X →L[ℝ] Y).le_opNorm (R u x)
    have h' := (R u).le_opNorm x
    have h'' := (safe.symm : Y →L[ℝ] X).le_opNorm (safe x)
    simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at h''
    change ‖safe (R u x)‖ ≤ _
    exact h.trans ((mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans (by
      change ‖(safe : X →L[ℝ] Y)‖ * (‖R u‖ * ‖x‖) ≤ _ * ‖safe x‖
      grw [h'']; ring_nf; rfl))
  · intro u
    exact S.toContinuousLinearMap.hasFDerivAt.comp u (der u)
  · intro u
    constructor
    · intro y
      change S (differential Q u (R u (S.symm y))) = y
      rw [right,S.apply_symm_apply]
    · intro x
      change R u (S.symm (S (differential Q u x))) = x
      rw [S.symm_apply_apply,left]
/-- The positive forcing convention of the domain solver gives exactly
the symmetric differential of the physical signed Stokes response. -/
private theorem identifyDifferential (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F)
    (sym : ∀ u v, B u v = B v u) (D : X → X → X) (L : X → X →L[ℝ] X)
    (cal : ∀ u v, D u v = -S.symm (0,B u v)) (lin : ∀ u v, L u v = v - (2 : ℝ) • D u v) :
    ∀ u v, L u v = differential (signedDuhamel S B) u v := by
  intro u v
  change _ = v - (-(S.symm (0,B u v)) + -(S.symm (0,B v u)))
  rw [lin,cal,sym v u,two_smul]


/-- Assemble the registered periodic critical product and its causal
inverse at the calibrated native Stokes coordinates. -/
theorem periodicResponseAssembly (domain : M4_2T.Context A X) (accepted : M4_2T.conclusion domain)
    (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) (sym : ∀ u v, B u v = B v u)
    (cal : ∀ u v, domain.signedStokes u v = S.symm (0,B u v))
    (dt visc : X →L[ℝ] F) (physical : ∀ u, (S u).2 = dt u + visc u) (safe : X ≃L[ℝ] Y) :
    conclusion (responseContext S B dt visc domain.inverse
      (fun r => 2 * ∑ j ∈ Finset.range (domain.blocks r + 1), (1 + 4 * domain.kappa * r)^j) safe) := by
  obtain ⟨_,hs,⟨hl,hi⟩,hb⟩ := accepted
  have hd := identifyDifferential S B sym domain.duhamel domain.linear
    (fun u v => (hs.2.2 u v).trans (congrArg Neg.neg (cal u v))) hl
  apply (signedGraphAssembly S B sym dt visc physical domain.inverse _ safe
    (fun u v => (hd u _).symm.trans (hi u v).1)
    (fun u v => (congrArg (domain.inverse u) (hd u v).symm).trans (hi u v).2)
    (fun r hr u hu => (hb r hr).2 u hu)).1

/-- Assemble the registered euclidean critical product and its causal
inverse at the calibrated native Stokes coordinates. -/
theorem euclideanResponseAssembly (domain : M4_2R.Context A X) (accepted : M4_2R.conclusion domain)
    (S : X ≃L[ℝ] A × F) (B : X →L[ℝ] X →L[ℝ] F) (sym : ∀ u v, B u v = B v u)
    (cal : ∀ u v, domain.signedStokes u v = S.symm (0,B u v))
    (dt visc : X →L[ℝ] F) (physical : ∀ u, (S u).2 = dt u + visc u) (safe : X ≃L[ℝ] Y) :
    conclusion (responseContext S B dt visc domain.inverse
      (fun r => 2 * ∑ j ∈ Finset.range (domain.blocks r + 1), (1 + 4 * domain.kappa * r)^j) safe) := by
  obtain ⟨_,hs,⟨hl,hi⟩,hb⟩ := accepted
  have hd := identifyDifferential S B sym domain.duhamel domain.linear
    (fun u v => (hs.2.2 u v).trans (congrArg Neg.neg (cal u v))) hl
  apply (signedGraphAssembly S B sym dt visc physical domain.inverse _ safe
    (fun u v => (hd u _).symm.trans (hi u v).1)
    (fun u v => (congrArg (domain.inverse u) (hd u v).symm).trans (hi u v).2)
    (fun r hr u hu => (hb r hr).2 u hu)).1

end
end AttackOnStokes.Bridges.M4_2

#print axioms AttackOnStokes.Bridges.M4_2.signedGraphAssembly
