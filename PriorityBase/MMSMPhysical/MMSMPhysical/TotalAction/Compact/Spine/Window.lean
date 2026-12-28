import MMSMPhysical.TotalAction.Compact.Spine.Field
import MMSMPhysical.TotalAction.Compact.Spine.Probe

/-! BX44–45. A physical equation is used only after testing.
The data of the force and the dissipation do not depend on the window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ν T : ℝ} {e R : ℝ → ℝ} {u : ℝ → H} {d : ℕ} {D : Model H}

/-- No derivatives of the kinetic energy or of the charge are assumed. -/
structure Readings (D : Model H) (d : ℕ) (ν T : ℝ) (u : ℝ → H) (e R : ℝ → ℝ) : Prop where
  mass : ∀ t ∈ Icc (0 : ℝ) T, e t = D.spec.moment 0 (u t)
  charge : ∀ t ∈ Icc (0 : ℝ) T, R t = D.spec.moment (d-1) (u t)
  bounds : BoundedMoments D.spec u T
  cont : ∀ φ ∈ D.test, ContinuousOn (fun t => ⟪φ,u t⟫) (Icc 0 T)
  law : ∀ φ ∈ D.test, ∀ t ∈ Ioo (0 : ℝ) T,
    HasDerivAt (fun s => ⟪φ,u s⟫) ⟪φ,D.force ν (u t)⟫ t

section Classical

variable {V P : Type} [AddCommGroup V] [Module ℝ V]

/-- These equalities concern individual spatial fields. There is no
time equation in a chart. The domains of validity allow a total map
on raw fields that agrees with the L² class on regular slices. -/
structure Chart (D : Model H) (Δ N : V → V) (G : P → V) where
  lift : V → H
  vel : V → Prop
  pres : P → Prop
  probe : H → Probe V
  pair : ∀ φ ∈ D.test, ∀ f, vel f → (probe φ).read f = ⟪φ,lift f⟫
  lap : ∀ φ ∈ D.test, ∀ f, vel f → (probe φ).Reads (Δ f) ⟪φ,D.spec.lap (lift f)⟫
  adv : ∀ φ ∈ D.test, ∀ f, vel f → (probe φ).Reads (N f) ⟪φ,D.B (lift f) (lift f)⟫
  grad : ∀ φ ∈ D.test, ∀ p, pres p → (probe φ).Reads (G p) 0

variable {Δ N : V → V} {G : P → V}

/-- Obtain scalar weak tests by differentiating a compact integral,
substituting the classical PDE, then removing the pressure. -/
theorem Chart.readings (c : Chart D Δ N G) (v dv : ℝ → V) (π : ℝ → P)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, c.vel (v t))
    (hp : ∀ t ∈ Ioo (0 : ℝ) T, c.pres (π t))
    (hr : ∀ φ ∈ D.test, (c.probe φ).Regular v dv T)
    (eqn : ∀ t ∈ Ioo (0 : ℝ) T, dv t = ν • Δ (v t) - N (v t) - G (π t))
    (hm : ∀ t ∈ Icc (0 : ℝ) T, e t = D.spec.moment 0 (c.lift (v t)))
    (hq : ∀ t ∈ Icc (0 : ℝ) T, R t = D.spec.moment (d-1) (c.lift (v t)))
    (hw : BoundedMoments D.spec (fun t => c.lift (v t)) T) :
    Readings D d ν T (fun t => c.lift (v t)) e R := by
  refine ⟨hm,hq,hw,?_,?_⟩
  · intro φ hφ
    exact (hr φ hφ).continuous.congr (fun t ht => (c.pair φ hφ _ (hv t ht)).symm)
  · intro φ hφ t ht
    have hu := hv t (Ioo_subset_Icc_self ht)
    have h := (hr φ hφ).differentiate ht
    rw [eqn t ht, (c.probe φ).rhs ν (c.lap φ hφ _ hu)
      (c.adv φ hφ _ hu) (c.grad φ hφ _ (hp t ht))] at h
    rw [Model.force, inner_sub_right, real_inner_smul_right]
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (c.pair φ hφ _ (hv s (Ioo_subset_Icc_self hs))).symm

end Classical

namespace Readings

theorem weak (r : Readings D d ν T u e R) :
    WeakFlow H u (fun t => D.force ν (u t)) T := by
  obtain ⟨L,_,hL⟩ := D.force_bound ν r.bounds
  exact WeakFlow.of_tests D.test D.core.dense
    (C := L) (fun t ht => hL t (Ioo_subset_Icc_self ht)) r.cont r.law

theorem observation (r : Readings D d ν T u e R) : Approximation u R T := by
  obtain ⟨C,hC,h⟩ := D.spec.approx (u := u) (T := T) (d-1) (r.bounds _)
  refine ⟨C,hC,?_⟩
  intro b hb
  obtain ⟨P,hP⟩ := h b hb
  refine ⟨P,fun t ht => ?_⟩
  rw [r.charge t ht]
  exact hP t ht

/-- (98). Preserve all four defining maps for the higher-dimensional
construction. All overlapping windows use the same u. -/
def tested (r : Readings D d ν T u e R) : Tested H ν T e (D.diss u) R where
  u := u
  F := fun t => D.force ν (u t)
  weak := r.weak
  kinetic := fun t ht => (r.mass t ht).trans (D.spec.moment_zero _)
  obs := r.observation
  diss := fun t _ => D.spec.moment_nonneg 2 (u t)
  lap := fun t => D.spec.lap (u t)
  transport := fun t => D.B (u t) (u t)
  equation := fun _ _ => rfl
  diffusion := fun t _ => D.spec.diffusion (u t)
  cancel := fun t _ => D.cancel (u t) (u t)

/-- (113) with the actual velocity, including zero energy. -/
theorem witness_two (r : Readings D d ν T u e R) (hd : d = 2)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    ∃ z : H, D.diss u t = ‖z‖ ^ 2 ∧ R t = ⟪r.tested.u t,z⟫ := by
  obtain ⟨z,hz,hp⟩ := D.spec.two (u t)
  refine ⟨z,hz,?_⟩
  have hc := r.charge t (Ioo_subset_Icc_self ht)
  rw [hd] at hc
  exact hc.trans hp

end Readings
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
