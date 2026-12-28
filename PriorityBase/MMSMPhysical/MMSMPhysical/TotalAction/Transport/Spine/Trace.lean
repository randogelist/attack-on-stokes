import MMSMPhysical.TotalAction.Transport.Spine.Weak

/-! BX37. Compact windows suffice, including for the initial trace. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace MMSMPhysical.TotalAction.Realize.R05

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ν T : ℝ} {e A R : ℝ → ℝ} {u : ℝ → H}

/-- A first inverse power of the cutoff suffices. For a charge of order
d-1 this follows from a uniform moment of order at least d. -/
def Approximation (u : ℝ → H) (R : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∃ P : H →L[ℝ] H,
    ∀ t ∈ Icc (0 : ℝ) T, |R t - ‖P (u t)‖ ^ 2| * b ≤ C

theorem Approximation.continuous (p : Approximation u R T)
    (hu : ContinuousOn u (Icc 0 T)) : ContinuousOn R (Icc 0 T) := by
  obtain ⟨C,hC,h⟩ := p
  intro r hr
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  let b := C / (ε / 3) + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (by positivity)
  have hc : C < ε / 3 * b := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp (lt_add_one _)
  obtain ⟨P,hP⟩ := h b hb
  let g := fun t => ‖P (u t)‖ ^ 2
  have hg : ContinuousOn g (Icc 0 T) :=
    (P.continuous.comp_continuousOn hu).norm.pow 2
  have err (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : dist (R s) (g s) < ε / 3 := by
    rw [Real.dist_eq]
    by_contra! hbad
    exact hc.not_ge ((mul_le_mul_of_nonneg_right hbad (zero_le_one.trans hb)).trans (hP s hs))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (hg r hr) (ε / 3) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hsr
  have hc' : dist (g r) (R r) < ε / 3 := by rw [dist_comm]; exact err r hr
  linarith only [dist_triangle (R s) (g s) (R r), dist_triangle (g s) (g r) (R r),
    err s hs, hc', hd hs hsr]

/-- F is the projected right-hand side on the real solenoidal space. -/
structure Tested (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ν T : ℝ) (e A R : ℝ → ℝ) where
  u : ℝ → H
  F : ℝ → H
  weak : WeakFlow H u F T
  kinetic : ∀ t ∈ Icc (0 : ℝ) T, e t = ‖u t‖ ^ 2
  obs : Approximation u R T
  diss : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ A t
  lap : ℝ → H
  transport : ℝ → H
  equation : ∀ t ∈ Ioo (0 : ℝ) T, F t = ν • lap t - transport t
  diffusion : ∀ t ∈ Ioo (0 : ℝ) T, ⟪u t, lap t⟫ = -A t
  cancel : ∀ t ∈ Ioo (0 : ℝ) T, ⟪u t, transport t⟫ = 0

theorem Tested.trace (x : Tested H ν T e A R) : TraceBlock ν T e A R := by
  refine ⟨x.weak.kinetic.congr x.kinetic, ?_, x.diss, x.obs.continuous x.weak.continuous, ?_⟩
  · intro r hr
    rw [x.kinetic r hr]
    exact sq_nonneg _
  · intro r hr
    have h := x.weak.energy hr
    rw [x.equation r hr, inner_sub_right, real_inner_smul_right,
      x.diffusion r hr, x.cancel r hr, show 2 * (ν * -A r - 0) = -(2 * ν * A r) by ring] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact x.kinetic s (Ioo_subset_Icc_self hs)

/-- (82). Apply the energy identity on the shorter closed interval. -/
theorem Tested.energy (x : Tested H ν T e A R) (hv : 0 < ν)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : ‖x.u r‖ ^ 2 ≤ e 0 := by
  rw [← x.kinetic r hr]
  have w := x.trace
  have h : TraceBlock ν r e A R :=
    ⟨w.kinetic.mono (Icc_subset_Icc le_rfl hr.2),
      fun t ht => w.energy t ⟨ht.1, ht.2.trans hr.2⟩,
      fun t ht => w.diss t ⟨ht.1, ht.2.trans_le hr.2⟩,
      w.charge.mono (Icc_subset_Icc le_rfl hr.2),
      fun t ht => w.balance t ⟨ht.1, ht.2.trans_le hr.2⟩⟩
  exact h.no_gain hv hr.1

/-- Dimension two uses just the |D| multiplier, on each interior slice. -/
def TwoWindows (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ν : ℝ) (e A R : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ x : Tested H ν T e A R,
    ∀ t ∈ Ioo (0 : ℝ) T, ∃ z : H, A t = ‖z‖ ^ 2 ∧ R t = ⟪x.u t, z⟫

theorem TwoWindows.result (p : TwoWindows H ν e A R) :
    OnRay ν e A R ∧ ∀ t, 0 < t → R t ^ 2 ≤ e t * A t := by
  constructor
  · intro T ht
    obtain ⟨x,_⟩ := p T ht
    exact x.trace
  · intro t ht
    obtain ⟨x,h⟩ := p (t+1) (ht.trans (lt_add_one _))
    have hr : t ∈ Ioo (0 : ℝ) (t+1) := ⟨ht, lt_add_one _⟩
    obtain ⟨z,hz,he⟩ := h t hr
    rw [x.kinetic t (Ioo_subset_Icc_self hr), hz, he, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

end MMSMPhysical.TotalAction.Realize.R05
end
