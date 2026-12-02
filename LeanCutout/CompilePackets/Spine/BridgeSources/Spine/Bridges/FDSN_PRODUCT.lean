import Spine.Bridges.M9_1
import Mathlib.MeasureTheory.Integral.Prod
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

noncomputable section
open M9_1 MeasureTheory Set
open scoped ContDiff
variable {d m : ℕ}

abbrev ProductPoint (d m : ℕ) := Spacetime d × Spatial m
abbrev ProductField (d m : ℕ) := ProductPoint d m → Spatial d × Spatial m

/-- Pullback commutes with the total spatial and spacetime derivative even
when a field is only smooth on a preterminal slab. At a nonsmooth point,
differentiability of the product lift would imply differentiability of the
base by restricting to a horizontal slice. -/
theorem raw_derivative_lift (u : Spacetime d → Spatial d) (z v : ProductPoint d m) :
    fderiv ℝ (fun q : ProductPoint d m => (u q.1, (0 : Spatial m))) z v =
      (fderiv ℝ u z.1 v.1, 0) := by
  by_cases h : DifferentiableAt ℝ u z.1
  · have hc := h.hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ (Spacetime d) (Spatial m)).hasFDerivAt
    have hh := hc.prodMk (hasFDerivAt_const (0 : Spatial m) z (𝕜 := ℝ))
    exact congrArg (fun F : ProductPoint d m →L[ℝ] Spatial d × Spatial m => F v) hh.fderiv
  · have h' : ¬ DifferentiableAt ℝ (fun q : ProductPoint d m => (u q.1, (0 : Spatial m))) z := by
      intro hh
      apply h
      have slice : DifferentiableAt ℝ (fun a : Spacetime d => (a, z.2)) z.1 :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      have hcomp := hh.fst.comp z.1 slice
      exact hcomp
    rw [fderiv_zero_of_not_differentiableAt h', fderiv_zero_of_not_differentiableAt h]
    rfl


abbrev BaseVelocity (d : ℕ) := Spacetime d → Spatial d
abbrev BasePressure (d : ℕ) := Spacetime d → ℝ

def baseDir (e : Spacetime d) (u : BaseVelocity d) (z : Spacetime d) := fderiv ℝ u z e
def baseLaplacian (u : BaseVelocity d) (z : Spacetime d) :=
  ∑ i : Fin d, baseDir (spaceAxis i) (baseDir (spaceAxis i) u) z
def baseGradient (p : BasePressure d) (z : Spacetime d) : Spatial d :=
  fun i => fderiv ℝ p z (spaceAxis i)
def baseResidual (ν : ℝ) (u : BaseVelocity d) (p : BasePressure d) (f : BaseVelocity d) (z : Spacetime d) :=
  baseDir (1, 0) u z - ν • baseLaplacian u z + baseDir (0, u z) u z + baseGradient p z - f z

def liftVelocity (u : BaseVelocity d) : ProductField d m := fun z => (u z.1, 0)
def liftPressure (p : BasePressure d) : ProductPoint d m → ℝ := fun z => p z.1

theorem derivative_lift (u : BaseVelocity d) (z v : ProductPoint d m) :
    fderiv ℝ (liftVelocity u) z v = (fderiv ℝ u z.1 v.1, 0) := by
  exact raw_derivative_lift u z v

theorem derivative_lift_pressure (p : BasePressure d) (z v : ProductPoint d m) :
    fderiv ℝ (liftPressure p) z v = fderiv ℝ p z.1 v.1 := by
  let pr := ContinuousLinearMap.fst ℝ (Spacetime d) (Spatial m)
  by_cases h : DifferentiableAt ℝ p z.1
  · have hc := h.hasFDerivAt.comp z pr.hasFDerivAt
    exact congrArg (fun F : ProductPoint d m →L[ℝ] ℝ => F v) hc.fderiv
  · have h' : ¬ DifferentiableAt ℝ (liftPressure p) z := by
      intro hh
      have slice : DifferentiableAt ℝ (fun a : Spacetime d => (a, z.2)) z.1 :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      have hcomp := hh.comp z.1 slice
      exact h hcomp
    rw [fderiv_zero_of_not_differentiableAt h', fderiv_zero_of_not_differentiableAt h]
    rfl

def prodDir (e : ProductPoint d m) (U : ProductField d m) (z : ProductPoint d m) :=
  fderiv ℝ U z e

theorem horizontal_lift (e : Spacetime d) (u : BaseVelocity d) :
    prodDir (e, (0 : Spatial m)) (liftVelocity u) = liftVelocity (baseDir e u) := by
  funext z
  exact derivative_lift u z (e, 0)

theorem vertical_lift (e : Spatial m) (u : BaseVelocity d) :
    prodDir (0, e) (liftVelocity u) = 0 := by
  funext z
  change fderiv ℝ _ z (0, e) = (0,0)
  simp [derivative_lift]

def prodLaplacian (U : ProductField d m) (z : ProductPoint d m) :=
  (∑ i : Fin d, prodDir (spaceAxis i, 0) (prodDir (spaceAxis i, 0) U) z) +
   ∑ j : Fin m, prodDir (0, Pi.single j 1) (prodDir (0, Pi.single j 1) U) z

theorem laplacian_lift (u : BaseVelocity d) (z : ProductPoint d m) :
    prodLaplacian (liftVelocity u) z = (baseLaplacian u z.1, 0) := by
  simp only [prodLaplacian, horizontal_lift, vertical_lift]
  simp [prodDir, liftVelocity, baseLaplacian]
  exact (map_sum (AddMonoidHom.inl (Spatial d) (Spatial m)) _ _).symm

def prodGradient (p : ProductPoint d m → ℝ) (z : ProductPoint d m) : Spatial d × Spatial m :=
  (fun i => fderiv ℝ p z (spaceAxis i, 0), fun j => fderiv ℝ p z (0, Pi.single j 1))

theorem gradient_lift (p : BasePressure d) (z : ProductPoint d m) :
    prodGradient (liftPressure p) z = (baseGradient p z.1, 0) := by
  apply Prod.ext
  · funext i
    exact derivative_lift_pressure p z (spaceAxis i, 0)
  · funext j
    simpa [prodGradient] using derivative_lift_pressure p z (0, Pi.single j 1)

def prodResidual (ν : ℝ) (U : ProductField d m) (p : ProductPoint d m → ℝ) (f : ProductField d m)
    (z : ProductPoint d m) :=
  prodDir ((1, 0), 0) U z - ν • prodLaplacian U z +
    prodDir ((0, (U z).1), (U z).2) U z + prodGradient p z - f z

theorem residual_lift (ν : ℝ) (u f : BaseVelocity d) (p : BasePressure d) (z : ProductPoint d m) :
    prodResidual ν (liftVelocity u) (liftPressure p) (liftVelocity f) z =
      (baseResidual ν u p f z.1, 0) := by
  simp only [prodResidual, laplacian_lift, gradient_lift, prodDir, derivative_lift]
  apply Prod.ext
  · rfl
  · simp [liftVelocity]

/-- The compact transverse factor is represented on its closed unit cell;
test fields and their derivatives live on its periodic cover. Integration
uses the product of the prescribed spatial measures. -/
def speedSq {k : ℕ} (v : Spatial k) : ℝ := ∑ i, (v i)^2
def productSpeedSq (v : Spatial d × Spatial m) : ℝ := speedSq v.1 + speedSq v.2

def gradSq (u : BaseVelocity d) (z : Spacetime d) : ℝ :=
  ∑ i : Fin d, speedSq ((baseDir (spaceAxis i) u) z)
def productGradSq (U : ProductField d m) (z : ProductPoint d m) : ℝ :=
  (∑ i : Fin d, productSpeedSq (prodDir (spaceAxis i, 0) U z)) +
    ∑ j : Fin m, productSpeedSq (prodDir (0, Pi.single j 1) U z)

theorem productGradSq_lift (u : BaseVelocity d) (z : ProductPoint d m) :
    productGradSq (liftVelocity u) z = gradSq u z.1 := by
  simp [productGradSq, horizontal_lift, vertical_lift, productSpeedSq, speedSq, gradSq, liftVelocity]

theorem div_lift (u : BaseVelocity d) (z : ProductPoint d m) :
    (∑ i : Fin d, (prodDir (spaceAxis i, 0) (liftVelocity u) z).1 i) +
      (∑ j : Fin m, (prodDir (0, Pi.single j 1) (liftVelocity u) z).2 j) =
      ∑ i : Fin d, (baseDir (spaceAxis i) u) z.1 i := by
  simp [horizontal_lift, vertical_lift, liftVelocity]

theorem trace_lift (u : BaseVelocity d) (x : Spatial d) (y : Spatial m) :
    liftVelocity u ((0, x), y) = (u (0, x), 0) := rfl

abbrev BaseState (d : ℕ) := BaseVelocity d × BasePressure d × BaseVelocity d
abbrev ProductState (d m : ℕ) :=
  ProductField d m × (ProductPoint d m → ℝ) × ProductField d m

def periodicCellContext (ν : ℝ) (μ : Measure (Spatial d)) (η : Measure (Spatial m))
    [SFinite μ] [IsFiniteMeasure η] (region : Set (Spatial d)) : Context (BaseState d) (ProductState d m) where
  volumeFactor := η.real univ
  lift b := (liftVelocity b.1, liftPressure b.2.1, liftVelocity b.2.2)
  residual b := (baseResidual ν b.1 b.2.1 b.2.2, b.2)
  liftResidual b := (prodResidual ν b.1 b.2.1 b.2.2, b.2)
  energy t b := ∫ x, speedSq (b.1 (t, x)) ∂μ
  liftEnergy t b := ∫ xy, productSpeedSq (b.1 ((t, xy.1), xy.2)) ∂μ.prod η
  dissipation t b := ∫ r in (0 : ℝ)..t, ∫ x, gradSq b.1 (r, x) ∂μ
  liftDissipation t b := ∫ r in (0 : ℝ)..t, ∫ xy, productGradSq b.1 ((r, xy.1), xy.2) ∂μ.prod η
  permitted b := ∃ a c : ℝ, 0 < a ∧ a < c ∧ ∃ K : Set (Spatial d), IsCompact K ∧
    ∀ t x, x ∈ region → (t ∉ Icc a c ∨ x ∉ K) → b.2.2 (t, x) = 0
  liftPermitted b := ∃ a c : ℝ, 0 < a ∧ a < c ∧ ∃ K : Set (Spatial d × Spatial m), IsCompact K ∧
    ∀ t x y, x ∈ region → y ∈ Icc (0 : Spatial m) 1 → (t ∉ Icc a c ∨ (x,y) ∉ K) → b.2.2 ((t,x),y) = 0
  cofinal b := ∀ s ∈ Ico (0 : ℝ) 1, ∀ M : ℝ, ∃ t ∈ Ioo s 1, ∃ x ∈ region, M < speedSq (b.1 (t,x))
  liftCofinal b := ∀ s ∈ Ico (0 : ℝ) 1, ∀ M : ℝ, ∃ t ∈ Ioo s 1, ∃ x ∈ region,
    ∃ y ∈ Icc (0 : Spatial m) 1, M < productSpeedSq (b.1 ((t,x),y))

/-- The exact volume factor holds for every finite transverse measure.
For the transverse unit torus take its Haar measure on a fundamental cell. -/
theorem periodicCellConclusion (ν : ℝ) (μ : Measure (Spatial d)) (η : Measure (Spatial m))
    [SFinite μ] [IsFiniteMeasure η] (region : Set (Spatial d)) :
    conclusion (periodicCellContext ν μ η region) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    exact Prod.ext (funext fun z => residual_lift ν b.1 b.2.2 b.2.1 z) rfl
  · intro t b
    constructor
    · change (∫ xy, productSpeedSq (liftVelocity b.1 ((t, xy.1), xy.2)) ∂μ.prod η) = _
      simpa [periodicCellContext, productSpeedSq, liftVelocity, speedSq] using
        (integral_fun_fst (μ := μ) (ν := η) (fun x => speedSq (b.1 (t,x))))
    · change (∫ r in (0 : ℝ)..t, ∫ xy, productGradSq (liftVelocity b.1) ((r, xy.1), xy.2) ∂μ.prod η) = _
      simp_rw [productGradSq_lift]
      have h (r : ℝ) := integral_fun_fst (μ := μ) (ν := η) (fun x => gradSq b.1 (r,x))
      simp only [smul_eq_mul] at h
      simp_rw [h]
      rw [intervalIntegral.integral_const_mul]
      rfl
  · intro b
    constructor
    · rintro ⟨a,c,ha,hac,K,hK,h⟩
      refine ⟨a,c,ha,hac,K ×ˢ Icc (0 : Spatial m) 1,hK.prod isCompact_Icc,?_⟩
      intro t x y hx hy ho
      have hh := h t x hx (ho.imp_right fun hxy xK => hxy ⟨xK,hy⟩)
      change (b.2.2 (t,x), (0 : Spatial m)) = 0
      rw [hh]
      rfl
    · intro grow s hs M
      obtain ⟨t,ht,x,hx,h⟩ := grow s hs M
      refine ⟨t,ht,x,hx,0,⟨le_rfl, zero_le_one⟩,?_⟩
      simpa [productSpeedSq, speedSq, liftVelocity, periodicCellContext] using h

/-- The normalized unit cell has transverse mass one, including dimension zero. -/
theorem unitCell_mass (m : ℕ) :
    (volume.restrict (Icc (0 : Spatial m) 1)).real univ = 1 := by
  simp [Measure.real, Real.volume_Icc_pi]


theorem baseResidual_on_smooth_fields (ν : ℝ) (u f : Field d) (p : Pressure d) (z : Spacetime d) :
    baseResidual ν u.val p.val f.val z =
      (differential ν u + spatialPressureGradient p - f).val z := by
  change _ = (directional (1,0) u).val z - ν • (spatialLaplacian u).val z +
    (transport u u).val z + (spatialPressureGradient p).val z - f.val z
  simp [baseResidual, baseDir, baseLaplacian, directional, spatialLaplacian,
    LinearMap.sum_apply, transport, spatialPressureGradient]
  rfl

end

end AttackOnStokes.Bridges.FDSN_PRODUCT
