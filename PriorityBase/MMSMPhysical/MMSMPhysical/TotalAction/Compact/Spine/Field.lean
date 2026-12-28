import MMSMPhysical.TotalAction.Compact.Spine.Dense
import MMSMPhysical.TotalAction.Compact.Spine.Carrier

/-! BX42–44. Estimates for the projected vector field in the inherited
norm. The cutoff integral may be constant zero on a compact domain. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def BoundedMoments (c : Calculus H) (u : ℝ → H) (T : ℝ) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, c.moment j (u t) ≤ C

/-- Scalar integration by parts on growing spatial balls. -/
def BoundaryLimit (x : ℝ) : Prop :=
  ∃ (I : ℝ → ℝ) (C : ℝ), Tendsto I atTop (𝓝 x) ∧ ∀ L ≥ 1, |I L| * L ≤ C

theorem BoundaryLimit.zero {x : ℝ} (h : BoundaryLimit x) : x = 0 := by
  obtain ⟨I,C,hI,hC⟩ := h
  by_contra hx
  have hp := abs_pos.mpr hx
  have he : ∀ᶠ L in atTop, |x| / 2 < |I L| :=
    hI.abs.eventually (lt_mem_nhds (by linarith : |x| / 2 < |x|))
  obtain ⟨L,hL,h1,h2⟩ :=
    (he.and ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_ge_atTop (C / (|x| / 2))))).exists
  have h3 := (div_le_iff₀ (by positivity : 0 < |x| / 2)).mp h2
  exact (not_lt_of_ge (hC L h1)) (h3.trans_lt (by
    rw [mul_comm L]
    exact mul_lt_mul_of_pos_right hL (zero_lt_one.trans_le h1)))

theorem boundary_periodic {x : ℝ} (h : x = 0) : BoundaryLimit x := by
  subst x
  exact ⟨fun _ => 0, 0, tendsto_const_nhds, fun L _ => by simp⟩

/-- Time-independent spatial data. The Sobolev estimate uses a single
integer order and constant fixed for the space, even for zero energy. -/
structure Model (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  spec : Calculus H
  B : H →ₗ[ℝ] H →ₗ[ℝ] H
  test : Set H
  core : TestCore test
  order : ℕ
  C : ℝ
  Cnn : 0 ≤ C
  product : ∀ f g, ‖B f g‖ ≤
    C * Real.sqrt (spec.moment 0 f + spec.moment order f) * Real.sqrt (spec.moment 2 g)
  boundary : ∀ f g, BoundaryLimit ⟪g, B f g⟫

namespace Model

variable (D : Model H)

def force (ν : ℝ) (f : H) : H := ν • D.spec.lap f - D.B f f

def diss (u : ℝ → H) : ℝ → ℝ := fun t => D.spec.moment 2 (u t)

theorem cancel (f g : H) : ⟪g,D.B f g⟫ = 0 := (D.boundary f g).zero

/-- (106). Bound all force terms by four compact moment bounds. -/
theorem force_bound {u : ℝ → H} {T : ℝ} (ν : ℝ)
    (w : BoundedMoments D.spec u T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) T, ‖D.force ν (u t)‖ ≤ L := by
  obtain ⟨K₀,h₀,w₀⟩ := w 0
  obtain ⟨K₂,h₂,w₂⟩ := w 2
  obtain ⟨K₄,h₄,w₄⟩ := w 4
  obtain ⟨K,hK,wK⟩ := w D.order
  have hc := D.Cnn
  refine ⟨|ν| * Real.sqrt K₄ + D.C * Real.sqrt (K₀ + K) * Real.sqrt K₂,
    by positivity, ?_⟩
  intro t ht
  have hl : ‖D.spec.lap (u t)‖ ≤ Real.sqrt K₄ := by
    have h := Real.sqrt_le_sqrt (w₄ t ht)
    rwa [← D.spec.lap_norm, Real.sqrt_sq (norm_nonneg _)] at h
  unfold force
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((D.product _ _).trans ?_))
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add (w₀ t ht) (wK t ht))) hc)
      (Real.sqrt_le_sqrt (w₂ t ht)) (Real.sqrt_nonneg _) (by positivity)

end Model
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
