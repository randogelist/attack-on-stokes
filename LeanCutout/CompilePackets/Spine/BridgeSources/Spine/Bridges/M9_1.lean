import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Abel
import Spine.Bridges.Prelude

/-! # M9.1 · FDSN_FORCED_GRAPH_IDENTITY

Scope. Fix ν>0, a classical pressure-form forced trajectory (u,p,f), and a smooth solenoidal
correction h with h(0)=0. Use the same time derivative and viscosity convention on both sides.

Registered identity. N(u+h,p,f+c(u,h))=N(u,p,f), (u+h)(0)=u(0), with
c=hₜ−νΔh+B(u,h)+B(h,u)+B(h,h).

Proof status in the dossier. Derived on the registered inputs. Exact fixed-pressure
compensated-force identity on paper in every dimension for the stated classical fields. Native
copies implement the periodic 3D gauge action; a pressure projection has separate
spatial-support requirements.

Dossier: endpoints/subspines/M9.1.md
-/

namespace AttackOnStokes.Bridges.M9_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X P A Z : Type*) where
  nu : ℝ
  dt : X → X
  lap : X → X
  convection : X → X → X
  increment : X → X → X
  residual : X → P → X → X
  trace : X → A
  permitted : X → Prop
  support : X → Set Z

variable {X P A Z : Type*} [AddCommGroup X] [Module ℝ X] (ctx : Context X P A Z)

/-- The pressure-form residual has an explicit force increment. Inputs: residualForce. -/
def step1 : Prop :=
  ∀ u h, ctx.increment u h = ctx.dt h - ctx.nu • ctx.lap h + ctx.convection u h + ctx.convection h u
    + ctx.convection h h

/-- The corrected pair preserves the complete residual and initial trace. Inputs: S1,
native_residual_momentum_on_open_slab, native_divergence_add_zero. -/
def step2 : Prop :=
  ∀ u h p f, ctx.permitted h → ctx.residual (u + h) p (f + ctx.increment u h) = ctx.residual u p f ∧
    ctx.trace (u + h) = ctx.trace u

/-- The force change is confined to the spacetime support of the correction. Inputs: S1,
residualForce_eq_of_zero_germ, tsupport_residualForce_sub_subset. -/
def step3 : Prop :=
  ∀ u h, ctx.permitted h → ctx.support (ctx.increment u h) ⊆ ctx.support h

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

noncomputable section
open Filter Set
open scoped Topology ContDiff

abbrev Spatial (d : ℕ) := Fin d → ℝ
abbrev Spacetime (d : ℕ) := ℝ × Spatial d

/-- Smooth vector fields in Cartesian spacetime coordinates. Periodic lifts
may be used in the same pointwise identities. -/
def smoothFields (d : ℕ) : Submodule ℝ (Spacetime d → Spatial d) where
  carrier := {u | ContDiff ℝ ∞ u}
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : Spacetime d => (0 : Spatial d)))
  add_mem' := fun {u v} hu hv => (show ContDiff ℝ ∞ u from hu).add (show ContDiff ℝ ∞ v from hv)
  smul_mem' := fun r u hu => (contDiff_const : ContDiff ℝ ∞ (fun _ : Spacetime d => r)).smul (show ContDiff ℝ ∞ u from hu)

variable {d : ℕ}
abbrev Field (d : ℕ) := ↥(smoothFields d)

theorem field_smooth (u : Field d) : ContDiff ℝ ∞ u.val := u.property

/-- Differentiate along a fixed spacetime direction. -/
def directional (e : Spacetime d) : Field d →ₗ[ℝ] Field d where
  toFun u := ⟨fun z => fderiv ℝ u.val z e, ((field_smooth u).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' u v := by
    apply Subtype.ext
    funext z
    change fderiv ℝ (u.val + v.val) z e = _
    rw [fderiv_add ((field_smooth u).differentiable (by norm_num) z)
      ((field_smooth v).differentiable (by norm_num) z)]
    rfl
  map_smul' r u := by
    apply Subtype.ext
    funext z
    change fderiv ℝ (r • u.val) z e = _
    rw [fderiv_const_smul ((field_smooth u).differentiable (by norm_num) z)]
    rfl

def spaceAxis (i : Fin d) : Spacetime d := (0, Pi.single i 1)

def spatialLaplacian : Field d →ₗ[ℝ] Field d :=
  ∑ i : Fin d, (directional (spaceAxis i)).comp (directional (spaceAxis i))

/-- The spatial advective derivative of v along u. -/
def transport (u v : Field d) : Field d :=
  ⟨fun z => fderiv ℝ v.val z (0, u.val z),
    ((field_smooth v).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const.prodMk (field_smooth u))⟩

private theorem transport_add_left (u h v : Field d) :
    transport (u + h) v = transport u v + transport h v := by
  apply Subtype.ext
  funext z
  change fderiv ℝ v.val z (0, u.val z + h.val z) =
    fderiv ℝ v.val z (0, u.val z) + fderiv ℝ v.val z (0, h.val z)
  simpa only [Prod.mk_add_mk, zero_add] using (fderiv ℝ v.val z).map_add (0, u.val z) (0, h.val z)

private theorem transport_add_right (u v h : Field d) :
    transport u (v + h) = transport u v + transport u h := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (v.val + h.val) z (0, u.val z) = _
  rw [fderiv_add ((field_smooth v).differentiable (by norm_num) z)
    ((field_smooth h).differentiable (by norm_num) z)]
  rfl

def forceIncrement (ν : ℝ) (u h : Field d) : Field d :=
  directional (1, 0) h - ν • spatialLaplacian h + transport u h + transport h u + transport h h

def differential (ν : ℝ) (u : Field d) : Field d :=
  directional (1, 0) u - ν • spatialLaplacian u + transport u u

theorem differential_add (ν : ℝ) (u h : Field d) :
    differential ν (u + h) = differential ν u + forceIncrement ν u h := by
  simp only [differential, forceIncrement, map_add, smul_add, transport_add_left, transport_add_right]
  abel

private theorem directional_zero_germ (h : Field d) (z e : Spacetime d)
    (hg : h.val =ᶠ[𝓝 z] 0) : (directional e h).val =ᶠ[𝓝 z] 0 := by
  filter_upwards [hg.fderiv (𝕜 := ℝ)] with x hx
  change fderiv ℝ h.val x e = 0
  rw [hx]
  simp

private theorem increment_support (ν : ℝ) (u h : Field d) :
    tsupport (forceIncrement ν u h).val ⊆ tsupport h.val := by
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra outside
  have germ := notMem_tsupport_iff_eventuallyEq.mp outside
  have hD (e : Spacetime d) := (directional_zero_germ h z e germ).self_of_nhds
  have hDD (e : Spacetime d) :=
    (directional_zero_germ (directional e h) z e (directional_zero_germ h z e germ)).self_of_nhds
  have hLap : (spatialLaplacian h).val z = 0 := by
    simp [spatialLaplacian, LinearMap.sum_apply, hDD]
  have hDF : fderiv ℝ h.val z = 0 := by simpa using germ.fderiv_eq (𝕜 := ℝ)
  have hz0 : h.val z = 0 := germ.self_of_nhds
  apply hz
  change (directional (1, 0) h).val z - ν • (spatialLaplacian h).val z
    + fderiv ℝ h.val z (0, u.val z) + fderiv ℝ u.val z (0, h.val z)
    + fderiv ℝ h.val z (0, h.val z) = 0
  simp [hD, hLap, hDF, hz0]
  exact (fderiv ℝ u.val z).map_zero

/-- At fixed pressure only its gradient enters the graph, so the pressure
carrier and its gradient realization may be chosen by the caller. -/
def cartesianContext (d : ℕ) {P : Type*} (ν : ℝ) (grad : P → Field d) :
    Context (Field d) P (Spatial d → Spatial d) (Spacetime d) where
  nu := ν
  dt := directional (1, 0)
  lap := spatialLaplacian
  convection := transport
  increment := forceIncrement ν
  residual u p f := differential ν u + grad p - f
  trace u x := u.val (0, x)
  permitted h := (∀ x, h.val (0, x) = 0) ∧
    ∀ z, ∑ i : Fin d, (directional (spaceAxis i) h).val z i = 0
  support h := tsupport h.val

theorem cartesianConclusion {P : Type*} (ν : ℝ) (grad : P → Field d) :
    conclusion (cartesianContext d ν grad) := by
  refine ⟨fun _ _ => rfl, ?_, fun u h _ => increment_support ν u h⟩
  intro u h p f permitted
  constructor
  · change differential ν (u + h) + grad p - (f + forceIncrement ν u h) = _
    rw [differential_add]
    change _ = differential ν u + grad p - f
    abel
  · funext x
    change u.val (0, x) + h.val (0, x) = _
    rw [permitted.1 x, add_zero]
    rfl

abbrev Pressure (d : ℕ) := {p : Spacetime d → ℝ // ContDiff ℝ ∞ p}

def spatialPressureGradient (p : Pressure d) : Field d :=
  ⟨fun z i => fderiv ℝ p.val z (spaceAxis i), contDiff_pi.mpr
    (fun i => (p.property.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)⟩

theorem fixedPressureConclusion (d : ℕ) (ν : ℝ) :
    conclusion (cartesianContext d ν spatialPressureGradient) :=
  cartesianConclusion ν spatialPressureGradient

end

noncomputable section
open scoped ContDiff
variable {d : ℕ}

def spatialShift (a : Spatial d) : Field d →ₗ[ℝ] Field d where
  toFun u := ⟨fun z => u.val (z + (0, a)), (field_smooth u).comp (contDiff_id.add contDiff_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_directional (a : Spatial d) (e : Spacetime d) (u : Field d) :
    spatialShift a (directional e u) = directional e (spatialShift a u) := by
  apply Subtype.ext
  funext z
  change fderiv ℝ u.val (z + (0, a)) e = fderiv ℝ (fun x => u.val (x + (0, a))) z e
  rw [fderiv_comp_add_right]

theorem shift_transport (a : Spatial d) (u v : Field d) :
    spatialShift a (transport u v) = transport (spatialShift a u) (spatialShift a v) := by
  apply Subtype.ext
  funext z
  change fderiv ℝ v.val (z + (0, a)) (0, u.val (z + (0, a))) =
    fderiv ℝ (fun x => v.val (x + (0, a))) z (0, u.val (z + (0, a)))
  rw [fderiv_comp_add_right]

theorem shift_laplacian (a : Spatial d) (u : Field d) :
    spatialShift a (spatialLaplacian u) = spatialLaplacian (spatialShift a u) := by
  simp only [spatialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, shift_directional]

/-- Joint translation of the original path and correction translates the force
increment, including both mixed transports and the viscous Laplacian. -/
theorem shift_forceIncrement (ν : ℝ) (a : Spatial d) (u h : Field d) :
    spatialShift a (forceIncrement ν u h) = forceIncrement ν (spatialShift a u) (spatialShift a h) := by
  simp only [forceIncrement, map_add, map_sub, map_smul, shift_directional, shift_laplacian, shift_transport]

/-- Unit-torus fields presented as smooth lifts invariant under every
integer spatial period. -/
def PeriodicLift (u : Field d) : Prop :=
  ∀ k : Fin d → ℤ, spatialShift (fun i => (k i : ℝ)) u = u

theorem corrected_force_periodic (ν : ℝ) {u h f : Field d}
    (hu : PeriodicLift u) (hh : PeriodicLift h) (hf : PeriodicLift f) :
    PeriodicLift (u + h) ∧ PeriodicLift (f + forceIncrement ν u h) := by
  exact ⟨fun k => by rw [map_add, hu k, hh k],
    fun k => by rw [map_add, hf k, shift_forceIncrement, hu k, hh k]⟩

end

noncomputable section
open scoped ContDiff
variable {d : ℕ}

def shiftPressure (a : Spatial d) (p : Pressure d) : Pressure d :=
  ⟨fun z => p.val (z + (0, a)), p.property.comp (contDiff_id.add contDiff_const)⟩

theorem shift_pressureGradient (a : Spatial d) (p : Pressure d) :
    spatialShift a (spatialPressureGradient p) = spatialPressureGradient (shiftPressure a p) := by
  apply Subtype.ext
  funext z i
  change fderiv ℝ p.val (z + (0, a)) (spaceAxis i) =
    fderiv ℝ (fun x => p.val (x + (0, a))) z (spaceAxis i)
  rw [fderiv_comp_add_right]

theorem fixedPressure_residual_periodic (ν : ℝ) (u f : Field d) (p : Pressure d)
    (hu : PeriodicLift u) (hf : PeriodicLift f)
    (hp : ∀ k : Fin d → ℤ, shiftPressure (fun i => (k i : ℝ)) p = p) :
    PeriodicLift (differential ν u + spatialPressureGradient p - f) := by
  intro k
  simp only [differential, map_add, map_sub, map_smul, shift_directional, shift_laplacian,
    shift_transport, shift_pressureGradient, hu k, hf k, hp k]

end

end AttackOnStokes.Bridges.M9_1
