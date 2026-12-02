import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Spine.M07.RegularRepresentation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Spine.Bridges.M5_2

/-! # EH01 · GGH_NORMALIZED_EHRENFEST_GENERATOR

Scope. Fix physical horizon T. On an open admitted segment of a(τ)=exp(τ)θ, θ≠0, assume the
actual graph trajectory u is C¹ in τ, F(u)=Ea, F(u)=u−Q(u,u), Q symmetric, E linear and
Rᵤ=(DF(u))⁻¹ in the native real Hilbert space.

Registered identity. On one admitted log-amplitude chart, u′=u+R_uQ(u,u) and ψ′=Kψ, K*=−K.

Proof status in the dossier. Derived on the registered inputs. The strong-operator product rule
genuinely differentiates the two-input quadratic term. The native C¹ chart, inverse, real
Hilbert inner product and nonzero graph trace are inputs; τ is log amplitude at fixed physical
horizon.

Dossier: endpoints/subspines/EH01.md
-/

namespace AttackOnStokes.Bridges.EH01

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] where
  arc : Set ℝ
  path : ℝ → X
  normalized : ℝ → X
  velocity : ℝ → X
  quadratic : ℝ → X → X
  inverse : ℝ → X → X
  generator : ℝ → X →L[ℝ] X

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (ctx : Context X)

/-- The radial derivative exists in the graph space on an admitted chart. Inputs: hasDerivAt_apply. -/
def step1 : Prop :=
  ∀ t ∈ ctx.arc, HasDerivAt ctx.path (ctx.velocity t) t

/-- Apply the inverse to the radial defect. Inputs: S1. -/
def step2 : Prop :=
  ∀ t ∈ ctx.arc, ctx.velocity t = ctx.path t + ctx.inverse t (ctx.quadratic t (ctx.path t))

/-- The normalized motion has a skew-adjoint generator. Inputs: S2. -/
def step3 : Prop :=
  ∀ t ∈ ctx.arc, ctx.normalized t = ‖ctx.path t‖⁻¹ • ctx.path t ∧ HasDerivAt ctx.normalized
    (ctx.generator t (ctx.normalized t)) t ∧ ∀ x, (ctx.generator t).adjoint x = -ctx.generator t x

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ t ∈ ctx.arc, HasDerivAt ctx.path (ctx.path t + ctx.inverse t (ctx.quadratic t (ctx.path t))) t ∧
    HasDerivAt ctx.normalized (ctx.generator t (ctx.normalized t)) t ∧ ∀ x, (ctx.generator t).adjoint x =
    -ctx.generator t x

open scoped InnerProductSpace in
private theorem normalizedDerivative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℝ → H} {t : ℝ} (G : H →L[ℝ] H) (hu : u t ≠ 0)
    (du : HasDerivAt u (u t + G (u t)) t) :
    let ψ := fun s => ‖u s‖⁻¹ • u s
    HasDerivAt ψ (G (ψ t) - ⟪ψ t, G (ψ t)⟫_ℝ • ψ t) t := by
  let x := u t
  let v := x + G x
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have dn : HasDerivAt (fun s => ‖u s‖) (⟪x, v⟫_ℝ / ‖x‖) t := by
    have d := du.norm_sq.sqrt (pow_ne_zero 2 hn)
    simpa [Real.sqrt_sq (norm_nonneg _), x, v, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using d
  have d := (dn.inv hn).smul du
  dsimp only
  convert d using 1
  · rfl
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, smul_smul,
    inner_add_right, real_inner_self_eq_norm_sq, smul_add, Pi.inv_apply, v, x]
  match_scalars <;> field_simp [show ‖u t‖ ≠ 0 from hn] <;> ring

open scoped InnerProductSpace in
noncomputable def generatorAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H →L[ℝ] H) (ψ : H) : H →L[ℝ] H :=
  let S := (1/2 : ℝ) • (G + G.adjoint)
  let A := (1/2 : ℝ) • (G - G.adjoint)
  let P := InnerProductSpace.rankOne ℝ ψ ψ
  A + S.comp P - P.comp S

open scoped InnerProductSpace in
theorem generator_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H →L[ℝ] H) (ψ : H) (hψ : ‖ψ‖ = 1) :
    (generatorAt G ψ).adjoint = -generatorAt G ψ ∧
    generatorAt G ψ ψ = G ψ - ⟪ψ, G ψ⟫_ℝ • ψ := by
  let S := (1/2 : ℝ) • (G + G.adjoint)
  let A := (1/2 : ℝ) • (G - G.adjoint)
  let P := InnerProductSpace.rankOne ℝ ψ ψ
  have hS : S.adjoint = S := by simp [S, add_comm]
  have hA : A.adjoint = -A := by simp [A, ← smul_neg]
  constructor
  · change (A + S.comp P - P.comp S).adjoint = -_
    simp only [map_sub, map_add, ContinuousLinearMap.adjoint_comp, hS, hA,
      show P.adjoint = P by simp [P]]
    change -A + P.comp S - S.comp P = -(A + S.comp P - P.comp S)
    abel
  · have proj : P ψ = ψ := by simp [P, hψ]
    have sym : ⟪ψ, G.adjoint ψ⟫_ℝ = ⟪ψ, G ψ⟫_ℝ :=
      (G.adjoint_inner_right ψ ψ).trans (real_inner_comm _ _)
    change A ψ + S (P ψ) - P (S ψ) = _
    rw [proj]
    simp only [S, A, P, smul_apply, add_apply,
      sub_apply, InnerProductSpace.rankOne_apply, real_inner_smul_right,
      inner_add_right, sym]
    module

open scoped InnerProductSpace in
/-- Differentiate the calibrated graph along log amplitude and normalize in
the real graph metric. The skew generator is A + S P - P S. -/
theorem ofRadialGraph {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (arc : Set ℝ) (ho : IsOpen arc)
    (Q : H →L[ℝ] (H →L[ℝ] H)) (u : ℝ → H) (heatDirection : H)
    (hn : heatDirection ≠ 0) (du : DifferentiableOn ℝ u arc)
    (R : ℝ → H →L[ℝ] H)
    (graph : ∀ t ∈ arc, criticalDuhamelGraph Q (u t) = Real.exp t • heatDirection)
    (left : ∀ t ∈ arc, ∀ h, R t (gghLinearized Q (u t) h) = h) :
    let ψ := fun t => ‖u t‖⁻¹ • u t
    let G := fun t => (R t).comp (Q (u t))
    let c : Context H := ⟨arc, u, ψ, deriv u, fun _ x => Q x x,
      fun t => R t, fun t => generatorAt (G t) (ψ t)⟩
    step1 c ∧ step2 c ∧ step3 c ∧ conclusion c := by
  let ψ := fun t => ‖u t‖⁻¹ • u t
  let G := fun t => (R t).comp (Q (u t))
  let c : Context H := ⟨arc, u, ψ, deriv u, fun _ x => Q x x,
    fun t => R t, fun t => generatorAt (G t) (ψ t)⟩
  have one : step1 c := fun t ht => ((du t ht).differentiableAt (ho.mem_nhds ht)).hasDerivAt
  have two : step2 c := by
    intro t ht
    let x := u t
    let v := deriv u t
    have hu : HasDerivAt u v t := one t ht
    have quad := ContinuousLinearMap.hasDerivAt_of_bilinear (B := Q) (fun _ => hu) (fun _ => hu)
    have deq : HasDerivAt (fun s => criticalDuhamelGraph Q (u s)) (gghLinearized Q x v) t := by
      exact HasDerivAt.sub hu quad
    have onArc : (fun s => Real.exp s • heatDirection) =ᶠ[nhds t] (fun s => criticalDuhamelGraph Q (u s)) :=
      Filter.mem_of_superset (ho.mem_nhds ht) (fun s hs => (graph s hs).symm)
    have key := (deq.congr_of_eventuallyEq onArc).unique ((Real.hasDerivAt_exp t).smul_const heatDirection)
    change gghLinearized Q x v = _ at key
    rw [← graph t ht] at key
    have delta : gghLinearized Q x (v - x) = Q x x := by
      have eq := key
      change v - (Q x v + Q v x) = x - Q x x at eq
      simp only [gghLinearized, map_sub, sub_apply]
      abel_nf at eq ⊢
      linear_combination (norm := abel) eq
    have rel := congrArg (R t) delta
    rw [left t ht] at rel
    change v = x + R t (Q x x)
    rw [← rel]
    abel
  have three : step3 c := by
    intro t ht
    have hne : u t ≠ 0 := by
      intro hz
      have h := graph t ht
      rw [hz] at h
      apply smul_ne_zero (Real.exp_pos t).ne' hn
      simpa [criticalDuhamelGraph] using h.symm
    have unit : ‖ψ t‖ = 1 := by simp [ψ, norm_smul, norm_inv, hne]
    obtain ⟨skew, action⟩ := generator_spec (G t) (ψ t) unit
    have der : HasDerivAt u (u t + G t (u t)) t := (two t ht) ▸ (one t ht)
    refine ⟨rfl, ?_, ?_⟩
    · change HasDerivAt ψ (generatorAt (G t) (ψ t) (ψ t)) t
      rw [action]
      exact normalizedDerivative (G t) hne der
    · intro x
      exact congrArg (fun L : H →L[ℝ] H => L x) skew
  refine ⟨one, two, three, ?_⟩
  intro t ht
  exact ⟨(two t ht) ▸ (one t ht), (three t ht).2⟩


end

end AttackOnStokes.Bridges.EH01
