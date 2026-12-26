import Spine.SunKernelL2

/-! The global upper bound for logarithmic energy of a normalized,
mean-zero density on a competitor of the prescribed measure. -/

namespace SteklovOdd

open Set MeasureTheory

def SunDualBound (α k : ℝ) : Prop :=
  ∀ E : Set ℝ, E ⊆ Ico (0:ℝ) (2*Real.pi) → MeasurableSet E →
    volume E = ENNReal.ofReal (2*Real.pi*α) →
    ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))) →
      (∫ y in E, g y) = 0 → (∫ y in E, g y ^ 2) = 1 →
      (∫ x in E, g x * (∫ y in E, sunK (x-y) * g y)) ≤ k

end SteklovOdd
