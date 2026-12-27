import MMSMPhysical.LocalNative.Spine.Overlap
import MMSMPhysical.LocalNative.Spine.Pasting
import MMSMPhysical.LocalNative.Spine.Coordinates
import MMSMPhysical.LocalNative.Spine.Heat

/-!
LA-BX06. One decoder for both the graph and the homogeneous launch.
The inputs compare spectra and smooth physical representatives. All
pasting, choice of overlap and evolution of the original datum are
performed below. No maximal-flow uniqueness is assumed.
-/

noncomputable section
open BTierLeanTreeMirror MeasureTheory Set
open scoped ENNReal Interval ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative
open CXCore
open CXCore.HeatKernel

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}

theorem Fixed.initial {A : Heat i ν} {b : SpaceField i} {δ : ℝ} {x : Traj A}
    (hx : Fixed A b δ x) (hδ : 0 < δ) (hs : ∀ z, A.S 0 z = z) :
    x ⟨0,left_mem_Icc.mpr zero_le_one⟩ = A.lift b := by
  let t : UnitTime := ⟨0,left_mem_Icc.mpr zero_le_one⟩
  have hp : A.P 0 = 0 := by
    have hu := A.toHeatKernel.regularized 0 le_rfl
    rw [zero_div, mul_zero] at hu
    exact norm_eq_zero.mp (le_antisymm
      (le_of_not_gt fun h => (not_lt_of_ge hu) (pow_pos h 4)) (norm_nonneg _))
  have hz : (show Traj A from A.toHeatKernel.Q δ x x) t = 0 := by
    rw [A.toHeatKernel.Q_apply hδ]
    have hi : A.toHeatKernel.integrand δ x x t = fun _ => 0 := by
      funext z
      simp [integrand, block, t, hp]
    rw [hi]
    simp
  unfold Fixed at hx
  have hr := congrArg (fun y : Traj A => y t) hx
  change x t = A.S (δ * 0) (A.lift b) + (show Traj A from A.toHeatKernel.Q δ x x) t at hr
  rw [hz, add_zero, mul_zero, hs] at hr
  exact hr

/-- The state z is the upper coordinate. Its two-step image J²z has
the units of the force. The physical frequency is W−1, so the diffusion
term is −ν(z−J²z). The projected flux is positive before subtraction. -/
def StrongModes (G : GraphInputs i ν) (s T : ℝ) (z : ℝ → G.V) : Prop :=
  let L := G.physical
  ∀ t ∈ tailSet s T, HasDerivWithinAt (fun r => L.J (L.J (z r)))
    ((-ν.val) • (z t - L.J (L.J (z t))) - L.flux (L.M (z t)) (L.M (z t)))
    (Ici 0) t

def decoded (G : GraphInputs i ν) (z : ℝ → G.V) (t : ℝ) :=
  G.physical.decode (G.physical.J (z t))

/-- The maps at order m are the unbounded higher spatial weights on
the smooth core. Only their restrictions to actual smooth states enter. -/
structure ChangeOfOrder (A : Heat i ν) (G : GraphInputs i ν) where
  high : A.B.X → G.V
  domain : Set A.B.X
  core : Set G.V
  orders : ℕ → G.V → G.V
  datum : ∀ a, (G.physical.decode (G.physical.J (high (A.lift (initial i a))))).1 =
    initial i a
  competitor : ∀ a u p H, Solves i ν a u p H →
    ∀ t ∈ Ico (0 : ℝ) H, high (A.lift (u t)) = G.physical.smooth (u t)

namespace ChangeOfOrder

variable {A : Heat i ν} {G : GraphInputs i ν} (C : ChangeOfOrder A G)

def liftPath (s δ : ℝ) (x : Traj A) (t : ℝ) := C.high (x (clock s δ t))

def smoothOn (s T : ℝ) (z : ℝ → G.V) : Prop :=
  (∀ t ∈ Icc s T, z t ∈ C.core) ∧
  ∀ m, ContDiffOn ℝ ∞ (fun t => C.orders m (z t)) (Icc s T)

def fields (s δ : ℝ) (x : Traj A) := decoded G (C.liftPath s δ x)

theorem competitor_eq {a : Data i} {u : ℝ → SpaceField i} {p : ℝ → ScalarField i}
    {H : ℝ} (sol : Solves i ν a u p H) (g : Gauge i p H) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H) :
    G.physical.decode (G.physical.J (C.high (A.lift (u t)))) = (u t,p t) := by
  rw [C.competitor a u p H sol t ht]
  exact G.physical.reconstruction a u p H sol g t ht

end ChangeOfOrder

/-- Analytic comparisons at a single case and viscosity.

* forward is the translated variation-of-constants identity for a given
  competitor, with the r5 quartic substitution written out.
* regular and differentiate are the spectral estimates for a supplied
  integral solution. Neither field provides a physical solution.
* synthesize applies to any regular curve satisfying the projected
  derivative identity. It has no initial data, fixed point or old arc.
-/
structure Comparison {A : Heat i ν} {G : GraphInputs i ν}
    (C : ChangeOfOrder A G) : Prop where
  forward : ∀ a u p H, Solves i ν a u p H → Gauge i p H →
    ∀ s ε : ℝ, 0 ≤ s → 0 < ε → s + ε < H →
    Continuous (fun t : UnitTime => A.lift (u (s + ε*t.val))) ∧
    ∀ t : UnitTime,
      A.lift (u (s + ε*t.val)) = A.S (ε*t.val) (A.lift (u s)) +
        ∫ z in (0 : ℝ)..1, A.toHeatKernel.block ε t z
          (A.lift (u (s + ε*(earlier t z).val))) (A.lift (u (s + ε*(earlier t z).val)))
  regular : ∀ a s b, Seed i ν a s b → ∀ δ, 0 < δ →
    ∀ x : Traj A, ‖x‖ ≤ 2 * ‖A.free δ b‖ → Fixed A b δ x → (∀ t, x t ∈ C.domain) ∧
      C.smoothOn s (s+δ) (C.liftPath s δ x)
  differentiate : ∀ a s b, Seed i ν a s b → ∀ δ, 0 < δ → ∀ x : Traj A,
    ‖x‖ ≤ 2 * ‖A.free δ b‖ → Fixed A b δ x → C.smoothOn s (s+δ) (C.liftPath s δ x) →
    StrongModes G s (s+δ) (C.liftPath s δ x)
  inverse : ∀ y : A.B.X, y ∈ C.domain →
    A.lift (G.physical.decode (G.physical.J (C.high y))).1 = y
  synthesize : ∀ s T, 0 ≤ s → s < T → ∀ z : ℝ → G.V,
    C.smoothOn s T z → StrongModes G s T z →
    Piece i ν s T (fun t => (decoded G z t).1) (fun t => (decoded G z t).2)

namespace Comparison
variable {A : Heat i ν} {G : GraphInputs i ν} {C : ChangeOfOrder A G}
  (R : Comparison C)

include R in
theorem old_path {a : Data i} {u : ℝ → SpaceField i} {p : ℝ → ScalarField i}
    {H s ε : ℝ} (sol : Solves i ν a u p H) (g : Gauge i p H)
    (hs : 0 ≤ s) (he : 0 < ε) (hl : s+ε < H) :
    ∃ y : Traj A, Fixed A (u s) ε y ∧
      ∀ t ∈ Icc s (s+ε), y (clock s ε t) = A.lift (u t) := by
  obtain ⟨hc,hm⟩ := R.forward a u p H sol g s ε hs he hl
  let y : Traj A := ⟨fun t => A.lift (u (s + ε*t.val)),hc⟩
  refine ⟨y,?_,?_⟩
  · unfold Fixed
    apply ContinuousMap.ext
    intro t
    rw [ContinuousMap.add_apply, A.toHeatKernel.Q_apply he]
    exact hm t
  · intro t ht
    change A.lift (u (s + ε*(clock s ε t).val)) = _
    rw [clock_val he ht, show s + ε*((t-s)/ε) = t by field_simp; ring]

include R in
theorem match_before {a : Data i} {u : ℝ → SpaceField i} {p : ℝ → ScalarField i}
    {H s δ : ℝ} (sol : Solves i ν a u p H) (g : Gauge i p H)
    (hs : 0 ≤ s) (hl : s < H) (hd : 0 < δ)
    {x : Traj A} (hx : Fixed A (u s) δ x) :
    ∃ r, s < r ∧ r < H ∧ ∀ t ∈ Ico s r, C.fields s δ x t = (u t,p t) := by
  obtain ⟨m,hm,hm'⟩ := exists_between hl
  have he : 0 < m-s := sub_pos.mpr hm
  have he' : s+(m-s) < H := by linarith
  obtain ⟨y,hy,ry⟩ := R.old_path sol g hs he he'
  obtain ⟨h,hh,_,hh',agree⟩ := hx.overlap hy hd he s
  refine ⟨s+h,by linarith,by linarith,?_⟩
  intro t ht
  have ht' : t ∈ Icc s (s+(m-s)) :=
    ⟨ht.1,ht.2.le.trans (by linarith)⟩
  have same := (agree t ⟨ht.1,ht.2.le⟩).trans (ry t ht')
  change G.physical.decode (G.physical.J (C.high (x (clock s δ t)))) = _
  rw [same]
  exact C.competitor_eq sol g t ⟨hs.trans ht.1,ht'.2.trans_lt he'⟩

/-- Launch and genuine restart. In the second branch the original
competitor already covers a nonempty interval beyond s. This avoids
requiring an extension of a Schwartz datum at a positive restart time. -/
include R in
theorem read (hzero : ∀ z, A.S 0 z = z) : PhysicalReadout A := by
  intro a s b seed δ hd x small fixed
  have hx : Fixed A b δ x := fixed
  have hs : 0 ≤ s := by
    rcases seed with ⟨e,_⟩|⟨h,_⟩
    · exact e.ge
    · exact h
  have hT : 0 < s+δ := add_pos_of_nonneg_of_pos hs hd
  obtain ⟨dom,sm⟩ := R.regular a s b seed δ hd x small hx
  have deriv := R.differentiate a s b seed δ hd x small hx sm
  let U := fun t => (C.fields s δ x t).1
  let P := fun t => (C.fields s δ x t).2
  have tail : Piece i ν s (s+δ) U P :=
    R.synthesize s (s+δ) hs (by linarith) _ sm deriv
  have eq (t : UnitTime) : A.lift (U (s + δ*t.val)) = x t := by
    change A.lift (G.physical.decode
      (G.physical.J (C.high (x (clock s δ (s + δ*t.val)))))).1 = x t
    rw [clock_eval s hd t]
    exact R.inverse _ (dom t)
  rcases seed with ⟨hs0,hb⟩|⟨hs',H,hl,v,q,sol,g,hb⟩
  · have init : U 0 = initial i a := by
      let t₀ : UnitTime := ⟨0,left_mem_Icc.mpr zero_le_one⟩
      have ht₀ : clock s δ 0 = t₀ := by
        simpa only [show t₀.val = 0 from rfl, mul_zero, add_zero, hs0] using clock_eval s hd t₀
      change (G.physical.decode (G.physical.J (C.high (x (clock s δ 0))))).1 = _
      rw [ht₀, show x t₀ = A.lift b from hx.initial hd hzero, hb]
      exact C.datum a
    have arc : Piece i ν 0 (s+δ) U P := by
      exact (congrArg (fun r => Piece i ν r (s+δ) U P) hs0).mp tail
    exact ⟨U,P,Piece.launch hT init arc,fun t _ => eq t⟩
  · have hu : Fixed A (v s) δ x := by rw [← hb]; exact hx
    obtain ⟨r,hr,hrH,matchOn⟩ := R.match_before sol g hs' hl hd hu
    obtain ⟨u,p,whole,later⟩ := paste hs' hr hrH hT sol tail matchOn
    refine ⟨u,p,whole,?_⟩
    intro t _
    rw [later _ (le_add_of_nonneg_right (mul_nonneg hd.le t.property.1))]
    exact eq t

end Comparison
end MMSMPhysical.LocalNative
end
