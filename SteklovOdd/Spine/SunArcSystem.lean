import Spine.SunReflect

/-! No assumption that the two arcs have equal width is needed. The gap
parameter is the nonnegative difference of half-widths. -/

namespace SteklovOdd

open Set Filter MeasureTheory

structure SunArcEquations (d a τ k : ℝ) (u z : ℝ → ℝ) : Prop where
  order : 0 ≤ d
  width : d < a
  separated : a < (Real.pi+d)/2
  threshold : 0 < τ
  continuous : Continuous u
  monotone : AntitoneOn u (Icc 0 Real.pi)
  left : u a = τ
  right : u (sunR d a) = -τ
  mean : (∫ x in (0 : ℝ)..a, u x) + (∫ x in sunR d a..Real.pi, u x) = 0
  integrable : ∀ l r, IntervalIntegrable z volume l r
  primitive : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi →
    (∫ x in l..r, z x) = u l - u r
  scale : 0 < k
  nonnegative : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) Real.pi), 0 ≤ z y
  equation : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) Real.pi), SunLogRow d a τ k z x

structure SunArcSystem (d a τ k : ℝ) (u z : ℝ → ℝ) : Prop
    extends SunArcEquations d a τ k u z where
  dual : 0 < d → SunDualData (sunGapMeasure d a) sunD (sunC d) (sunSlopeDiff d z) k

theorem SunArcSystem.zero_gap {d a τ k : ℝ} {u z : ℝ → ℝ}
    (h : SunArcSystem d a τ k u z) : d = 0 := by
  rcases h.order.eq_or_lt with he | hd
  · exact he.symm
  have ht : SunArcTrace d a τ u z :=
    ⟨hd, h.width, h.separated, h.threshold, h.continuous, h.monotone,
      h.left, h.right, h.mean, h.integrable, h.primitive⟩
  exact (ht.impossible_of_log h.scale h.nonnegative h.equation (h.dual hd)).elim

theorem SunArcSystem.equal_widths {a b τ k α : ℝ} {u z : ℝ → ℝ}
    (h : SunArcSystem (a-b) a τ k u z) (hlen : a + b = Real.pi * α) :
    a = Real.pi * α / 2 ∧ b = Real.pi * α / 2 := by
  have he := h.zero_gap
  constructor <;> linarith only [he, hlen]

#print axioms SunArcSystem.zero_gap
#print axioms SunArcSystem.equal_widths

end SteklovOdd
