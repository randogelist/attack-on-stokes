import Spine.SunCentered
import Spine.SunAxisKernel
import Spine.SunArcSystem

/-! The two-window integral equation before differentiation. -/

namespace SteklovOdd

open Set Filter MeasureTheory

structure SunAxisProfile (a b τ k c : ℝ) (u : ℝ → ℝ) : Prop where
  order : b ≤ a
  width : 0 < b
  separated : a+b < Real.pi
  threshold : 0 < τ
  scale : 0 < k
  continuous : Continuous u
  monotone : StrictAntiOn u (Icc 0 Real.pi)
  left : u a = τ
  right : u (Real.pi-b) = -τ
  mean : (∫ x in (0:ℝ)..a, u x) + (∫ x in Real.pi-b..Real.pi, u x) = 0
  potential : ∀ x : ℝ, k * u x = c +
    ((∫ y in (0:ℝ)..a, (sunK (x-y)+sunK (x+y))*u y) +
      (∫ y in Real.pi-b..Real.pi, (sunK (x-y)+sunK (x+y))*u y))

theorem SunCentered.axis_profile {E : Set ℝ} {a b β τ k c s : ℝ} {g : ℝ → ℝ}
    (h : SunCentered E k c g) (hs : E ⊆ Ico (0:ℝ) (2*Real.pi))
    (ha : SunAxisArcs E a b β τ (fun x => s*g x)) :
    SunAxisProfile a b τ k (s*c) (fun x => s*g (x+β)) := by
  refine ⟨ha.order, ha.width, ha.separated, ha.threshold, h.scale,
    ha.continuous.comp (continuous_id.add continuous_const), ha.monotone,
    ha.left, ha.right, ha.mean, ?_⟩
  intro x
  rw [← ha.kernel hs x, mul_left_comm k, h.potential, mul_add, ← integral_const_mul]
  simp only [mul_left_comm s]

theorem SunAxisProfile.equations {a b τ k c : ℝ} {u z : ℝ → ℝ}
    (h : SunAxisProfile a b τ k c u)
    (hi : ∀ l r, IntervalIntegrable z volume l r)
    (hp : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi → (∫ x in l..r, z x) = u l-u r)
    (hn : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) Real.pi), 0 ≤ z y)
    (he : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) Real.pi), SunLogRow (a-b) a τ k z x) :
    SunArcEquations (a-b) a τ k u z := by
  have hr : sunR (a-b) a = Real.pi-b := by unfold sunR; ring
  exact ⟨sub_nonneg.mpr h.order, by linarith only [h.width], by linarith only [h.separated],
    h.threshold, h.continuous, h.monotone.antitoneOn, h.left, by rw [hr, h.right],
    by rw [hr, h.mean], hi, hp, h.scale, hn, he⟩

#print axioms SunCentered.axis_profile
#print axioms SunAxisProfile.equations

end SteklovOdd
