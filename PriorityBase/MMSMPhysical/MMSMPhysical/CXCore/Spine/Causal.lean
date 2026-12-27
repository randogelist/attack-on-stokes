import MMSMPhysical.CXCore.Spine.Atlas
import MMSMPhysical.CXCore.Spine.Energy
import MMSMPhysical.CXCore.Spine.Gluing
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
BX59–60. Derive uniqueness of normalized competitors and the two
graph calibrations from a single family of finite Stokes coordinates.
No choice of maximal flow occurs in the hypotheses on these coordinates.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace MMSMPhysical.CXCore

/-- All lengths in the hypotheses are positive. One can assign the
length-one slab at every other index. The cut is linear restriction on
arbitrary trajectories. Its identities hold prior to solving the PDE. -/
structure Coordinates (i : MMSM.Case) (ν : MMSM.RealViscosity) where
  A : ℝ → StokesEnergy i
  horizon : ∀ h, 0 < h → (A h).h = h
  viscosity : ∀ h, 0 < h → (A h).ν = ν.val
  domination : ∀ h, 0 < h → ∀ x, ∀ᵐ s : ℝ, ∀ hs : s ∈ Ico (0 : ℝ) h,
    charge i ((A h).read x ⟨s, hs.1⟩).1 ^ 2 ≤ ENNReal.ofReal ((A h).mid x s ^ 4)
  cut : ∀ h r, 0 < r → r ≤ h → (A h).B.X →ₗ[ℝ] (A r).B.X
  heat : ∀ h r hr le a, cut h r hr le ((A h).E a) = (A r).E a
  product : ∀ h r hr le x y, cut h r hr le ((A h).Q x y) =
    (A r).Q (cut h r hr le x) (cut h r hr le y)
  trace : ∀ h r hr le x (t : Time), t.val ≤ r →
    (A r).read (cut h r hr le x) t = (A h).read x t
  prefix_eq : ∀ a u p H, Solves i ν a u p H → Gauge i p H →
    ∀ h, 0 < h → h < H → ∃ x : (A h).B.X,
      x = (A h).E a + (A h).Q x x ∧
      ∀ t : Time, t.val ≤ h → (A h).read x t = (u t.val, p t.val)

namespace Coordinates

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} (C : Coordinates i ν)

/-- Match the operator bound to the physical length and the actual viscosity. -/
theorem physical_inverse_bound (h : ℝ) (hh : 0 < h) (v : (C.A h).B.X) :
    ‖((C.A h).slab.stokes.L v).symm.toContinuousLinearMap‖ ≤
      2 * Real.exp (ν.val * h + (32 * (C.A h).D ^ 4 / ν.val ^ 3) *
        ∫ t in (0 : ℝ)..h, (C.A h).mid v t ^ 4) := by
  have e := (C.A h).inverse_bound v
  rw [C.horizon h hh, C.viscosity h hh] at e
  exact e

/-- A physical competitor is encoded only on a strictly shorter interval. -/
theorem hit_of_prefix {a : Data i} {u : ℝ → SpaceField i} {p : ℝ → ScalarField i}
    {H h : ℝ} (sol : Solves i ν a u p H) (g : Gauge i p H)
    (hh : 0 < h) (hle : h < H) :
    ∃ x : (C.A h).B.X, (C.A h).slab.stokes.Hit a x ∧
      ∀ t : Time, t.val ≤ h → (C.A h).read x t = (u t.val, p t.val) := by
  obtain ⟨x, e, tr⟩ := C.prefix_eq a u p H sol g h hh hle
  exact ⟨x, sub_eq_iff_eq_add.mpr e, tr⟩

/-- The inverse at the midpoint of two prefixes forces both velocities
and gauged pressures to agree. No PDE uniqueness input is consumed. -/
theorem unique (C : Coordinates i ν) {a : Data i} {u v : ℝ → SpaceField i} {p q : ℝ → ScalarField i}
    {H : ℝ} (su : Solves i ν a u p H) (gp : Gauge i p H)
    (sv : Solves i ν a v q H) (gq : Gauge i q H)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H) : u t = v t ∧ p t = q t := by
  obtain ⟨r, hr, hrH⟩ := exists_between ht.2
  obtain ⟨x, hx, rx⟩ := C.hit_of_prefix su gp (ht.1.trans_lt hr) hrH
  obtain ⟨y, hy, ry⟩ := C.hit_of_prefix sv gq (ht.1.trans_lt hr) hrH
  have he : x = y := (C.A r).slab.stokes.unique hx hy
  subst y
  have e : (u t, p t) = (v t, q t) :=
    (rx ⟨t, ht.1⟩ hr.le).symm.trans (ry ⟨t, ht.1⟩ hr.le)
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem finite_cost (h : ℝ) (hh : 0 < h) (x : (C.A h).B.X) :
    (∫⁻ s, slabDensity (C.A h).slab.stokes h x s) ≠ ∞ := by
  let f : ℝ → ℝ := fun s => (C.A h).mid x s ^ 4
  have hi : IntervalIntegrable f volume 0 h := by
    have e : IntervalIntegrable f volume 0 (C.A h).h := (C.A h).fourth x
    rw [C.horizon h hh] at e
    exact e
  have hf : Integrable f (volume.restrict (Ico 0 h)) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le hh.le).mp hi
  have nn : ∀ᵐ s ∂volume.restrict (Ico 0 h), 0 ≤ f s :=
    Filter.Eventually.of_forall fun s => by unfold f; positivity
  let b := (Ico (0 : ℝ) h).indicator (fun s => ENNReal.ofReal (f s))
  have hb : (∫⁻ s, b s) ≠ ∞ := by
    unfold b
    rw [lintegral_indicator measurableSet_Ico, ← ofReal_integral_eq_lintegral_ofReal hf nn]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hb (lintegral_mono_ae ?_)
  filter_upwards [C.domination h hh x] with s hs
  by_cases hm : s ∈ Ico (0 : ℝ) h
  · have hm' : 0 ≤ s ∧ s < h := hm
    simp only [slabDensity, dif_pos hm', b, Set.indicator_of_mem hm]
    exact hs hm
  · have hm' : ¬(0 ≤ s ∧ s < h) := hm
    simp only [slabDensity, dif_neg hm']
    exact bot_le

/-- The identities on free evolutions and products imply restriction
of every graph hit, including rough ones. -/
theorem shorter (h r : ℝ) (hr : 0 < r) (le : r ≤ h)
    (a : Data i) (x : (C.A h).B.X) (hx : (C.A h).slab.stokes.Hit a x) :
    (C.A r).slab.stokes.Hit a (C.cut h r hr le x) := by
  change x - (C.A h).Q x x = (C.A h).E a at hx
  have he := congrArg (C.cut h r hr le) hx
  rw [map_sub, C.product, C.heat] at he
  exact he

def atlas (L : LocalTheory) : Atlas (flows L.windows i ν) where
  slab := fun h => (C.A h).slab
  cost := C.finite_cost
  shorter := fun h r hr le a x hx =>
    ⟨C.cut h r hr le x, C.shorter h r hr le a x hx, C.trace h r hr le x⟩
  encode := by
    intro a r hr hrl
    change ENNReal.ofReal r < ⨆ I : Window i ν a, ENNReal.ofReal I.val at hrl
    obtain ⟨I, hI⟩ := lt_iSup_iff.mp hrl
    have hi : r < I.val := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hI
    exact C.hit_of_prefix (L.on_window I).1 (L.on_window I).2 hr hi

end Coordinates
end MMSMPhysical.CXCore
end
