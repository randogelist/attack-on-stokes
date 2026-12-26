import Spine.FoldOrder

namespace SteklovOdd

open Set

structure GoodFold (k : ℝ → ℝ) : Prop where
  cont : Continuous k
  anti : AntitoneOn k (Icc (0 : ℝ) 2)
  lower : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    ε ≤ k |x - y| + k |x + y|

def RepresentsFold (A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)) (k : ℝ → ℝ) : Prop :=
  ∀ (w : C(ℝ, ℝ)) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → A w x = foldEval k w x

variable {k l : ℝ → ℝ} {A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)}

theorem foldIntegrand_continuous (hk : Continuous k) (w : C(ℝ, ℝ)) (x : ℝ) :
    Continuous (fun y => (k |x - y| + k |x + y|) * w y) :=
  ((hk.comp (continuous_const.sub continuous_id).abs).add
    (hk.comp (continuous_const.add continuous_id).abs)).mul w.continuous

theorem GoodFold.map (hk : GoodFold k) (ha : RepresentsFold A k)
    (w : C(ℝ, ℝ)) (hw : Falling w) : Falling (A w) := by
  constructor
  · intro x hx
    rw [ha w x hx]
    obtain ⟨ε, hε, h⟩ := hk.lower
    exact intervalIntegral.integral_nonneg zero_le_one fun y hy =>
      mul_nonneg (hε.le.trans (h x hx y hy)) (hw.1 _ hy)
  · intro x hx y hy hxy
    rw [ha w x hx, ha w y hy]
    exact foldEval_antitone hk.cont hk.anti hw hx hy hxy

theorem GoodFold.row (hk : GoodFold k) (ha : RepresentsFold A k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w, Falling w → ε * (∫ x in (0 : ℝ)..1, w x) ≤ A w 1 := by
  obtain ⟨ε, hε, h⟩ := hk.lower
  refine ⟨ε, hε, ?_⟩
  intro w hw
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [ha w 1 h1, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul w.continuous).intervalIntegrable _ _)
    ((foldIntegrand_continuous hk.cont w 1).intervalIntegrable _ _)
    fun y hy => mul_le_mul_of_nonneg_right (h 1 h1 y hy) (hw.1 _ hy)

theorem foldEval_mono (hk : Continuous k) (hl : Continuous l)
    (hkl : ∀ s ∈ Icc (0 : ℝ) 2, l s ≤ k s) {w : C(ℝ, ℝ)} (hw : Falling w)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : foldEval l w x ≤ foldEval k w x := by
  refine intervalIntegral.integral_mono_on zero_le_one
    ((foldIntegrand_continuous hl w x).intervalIntegrable _ _)
    ((foldIntegrand_continuous hk w x).intervalIntegrable _ _) ?_
  intro y hy
  have h₁ : |x - y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have h₂ : |x + y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (hkl _ ⟨abs_nonneg _, h₁⟩)
    (hkl _ ⟨abs_nonneg _, h₂⟩)) (hw.1 y hy)

theorem foldEval_sub (hk : Continuous k) (hl : Continuous l) (w : C(ℝ, ℝ)) (x : ℝ) :
    foldEval (fun s => l s - k s) w x = foldEval l w x - foldEval k w x := by
  unfold foldEval
  rw [← intervalIntegral.integral_sub
    ((foldIntegrand_continuous hl w x).intervalIntegrable _ _)
    ((foldIntegrand_continuous hk w x).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro y _
  ring

end SteklovOdd
