import MMSMPhysical.TotalAction.Realize.Spine.Mask

/-! BX30–32. A single Hilbert representative of a velocity on a ray. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace MMSMPhysical.TotalAction.Realize

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {V : Type*} [NormedAddCommGroup V]
variable {d : ℕ} {ν : ℝ} {e R : ℝ → ℝ}

structure RayLift (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Type*) [NormedAddCommGroup V] (ν : ℝ) (e R : ℝ → ℝ) where
  u : ℝ → H
  Z : ℝ → V
  lap : ℝ → H
  transport : ℝ → H
  pressure : ℝ → H
  A : ℝ → ℝ
  kinetic : ∀ t, 0 ≤ t → e t = ‖u t‖ ^ 2
  charge : ∀ t, 0 ≤ t → R t = ‖Z t‖ ^ 2
  con : ContinuousOn u (Ici 0)
  obs : ContinuousOn Z (Ici 0)
  evolution : ∀ t, 0 < t → HasDerivAt u (ν • lap t - transport t - pressure t) t
  diss : ∀ t, 0 < t → 0 ≤ A t
  diffusion : ∀ t, 0 < t → ⟪u t, lap t⟫ = -A t
  cancel : ∀ t, 0 < t → ⟪u t, transport t⟫ = 0
  grad : ∀ t, 0 < t → ⟪u t, pressure t⟫ = 0

theorem RayLift.trace (x : RayLift H V ν e R) : OnRay ν e x.A R := by
  intro T ht
  have sub : Icc 0 T ⊆ Ici 0 := fun _ h => h.1
  have w := trace_of_equation (ν := ν) x.u x.Z x.lap x.transport x.pressure x.A
    (x.con.mono sub) (x.obs.mono sub) (fun t h => x.evolution t h.1)
    (fun t h => x.diss t h.1) (fun t h => x.diffusion t h.1)
    (fun t h => x.cancel t h.1) (fun t h => x.grad t h.1)
  refine ⟨w.kinetic.congr (fun t h => x.kinetic t h.1), ?_, w.diss,
    w.charge.congr (fun t h => x.charge t h.1), ?_⟩
  · intro t h
    rw [x.kinetic t h.1]
    exact sq_nonneg _
  · intro t h
    apply (w.balance t h).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h.1] with s hs
    exact x.kinetic s (le_of_lt hs)

theorem RayLift.energy (x : RayLift H V ν e R) (hv : 0 < ν) (t : ℝ) (ht : 0 ≤ t) :
    ‖x.u t‖ ^ 2 ≤ e 0 := by
  rw [← x.kinetic t ht]
  rcases ht.eq_or_lt with h | h
  · exact (congrArg e h.symm).le
  · exact (x.trace t h).no_gain hv ht

theorem RayLift.interpolate (x : RayLift H V ν e R) (z : ℝ → H)
    (hz : ∀ t, 0 < t → x.A t = ‖z t‖ ^ 2)
    (hr : ∀ t, 0 < t → R t = ⟪x.u t, z t⟫)
    (t : ℝ) (ht : 0 < t) : R t ^ 2 ≤ e t * x.A t := by
  rw [x.kinetic t ht.le, hz t ht, hr t ht, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- The unprojected equation supplies time differentiation and the kinetic bound. -/
structure Frame (x : RayLift H V ν e R) (d : ℕ) (T k : ℝ) where
  P : ℕ → H →L[ℝ] H
  orth : ∀ i x y, ⟪P i x, P i y⟫ = ⟪P i x, y⟫
  nested : ∀ i x, P (i+1) (P i x) = P (i+1) x
  splitAt : ∀ j r, r ∈ Ioo (0 : ℝ) T →
    Split ν (frequency k (j+1)) (envelope d k (e 0) (fun i => ‖P i (x.u r)‖ ^ 2) j)
      (x.u r) (ν • x.lap r - x.transport r - x.pressure r) (P j (x.u r)) (P (j+1) (x.u r))
  ballMoment : ℝ
  shellMoment : ℕ → ℝ
  ball_nn : 0 ≤ ballMoment
  shell_nn : ∀ i, 0 ≤ shellMoment i
  ball_le : ballMoment ≤ k ^ (d-1) * (‖x.u T‖ ^ 2 - ‖P 0 (x.u T)‖ ^ 2)
  shell_le : ∀ i, shellMoment i ≤ frequency k (i+1) ^ (d-1) *
    (‖P i (x.u T)‖ ^ 2 - ‖P (i+1) (x.u T)‖ ^ 2)
  series : HasSum shellMoment (R T - ballMoment)

def Frame.masks {x : RayLift H V ν e R} {T k : ℝ}
    (p : Frame x d T k) (hv : 0 < ν) (ht : 0 < T) (hk : 0 < k) :
    Masks H d ν (e 0) T k (R T) where
  u := x.u
  du := fun r => ν • x.lap r - x.transport r - x.pressure r
  P := p.P
  orth := p.orth
  nested := p.nested
  con := x.con.mono (fun _ h => h.1)
  diff := fun t h => x.evolution t h.1
  energy := fun t h => x.energy hv t h.1
  atTime := ht.le
  radius := hk.le
  splitAt := p.splitAt
  ballMoment := p.ballMoment
  shellMoment := p.shellMoment
  ball_nn := p.ball_nn
  shell_nn := p.shell_nn
  ball_le := p.ball_le
  shell_le := p.shell_le
  series := p.series

def Frames (x : RayLift H V ν e R) (d : ℕ) : Prop :=
  ∀ t, 0 < t → Eligible d ν (e 0) t → Nonempty (Frame x d t (radius d ν t))

theorem strips_of_frames (x : RayLift H V ν e R) (hv : 0 < ν)
    (s : Frames x d) : Strips d ν (e 0) R := by
  intro t ht hs
  obtain ⟨u⟩ := s t ht hs
  exact ⟨(u.masks hv ht (radius_pos d hv ht)).strip⟩

end MMSMPhysical.TotalAction.Realize
end
