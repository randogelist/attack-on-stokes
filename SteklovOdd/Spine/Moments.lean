import Spine.Determinant
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Continuity of moving sector integrals even for discontinuous densities. -/

namespace SteklovOdd

open MeasureTheory

theorem continuous_sector_integral {f l r : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun z => ∫ x in l z..r z, f x) := by
  have h := intervalIntegral.continuous_primitive hf 0
  have he : (fun z => ∫ x in l z..r z, f x) =
      (fun z => (∫ x in (0 : ℝ)..r z, f x) - ∫ x in (0 : ℝ)..l z, f x) := by
    funext z
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (intervalIntegral.integral_add_adjacent_intervals (hf 0 (l z)) (hf (l z) (r z)))))
  rw [he]
  exact (h.comp hr).sub (h.comp hl)

/-- Each column may use a different locally integrable trace times density. -/
theorem continuous_moment_matrix {ι : Type*} (A : ℝ → Matrix ι ι ℝ)
    (f l r : ι → ℝ → ℝ)
    (hf : ∀ j a b, IntervalIntegrable (f j) volume a b)
    (hl : ∀ i, Continuous (l i)) (hr : ∀ i, Continuous (r i))
    (hA : ∀ z i j, A z i j = ∫ x in l i z..r i z, f j x) :
    Continuous A := by
  apply continuous_matrix
  intro i j
  simp only [hA]
  exact continuous_sector_integral (hf j) (hl i) (hr i)

end SteklovOdd
