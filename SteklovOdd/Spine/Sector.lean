import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic

/-!
Finite comparisons for the disk sector argument. The local mass bound is
an input from the reflected first-mode inequality. No spectral assumptions
are needed for the subsequent finite sums.
-/

namespace SteklovOdd

section Sector

variable {ι : Type*}
variable {F P : ℝ → ℝ} {α q π₀ : ℝ}
variable {width frac mass energy : ι → ℝ}

/-- Equation (10), including the exact equality condition. -/
theorem sectorCost
    (hw : ∀ i, 0 < width i)
    (hs : ∀ i, F (frac i) ≤ P (frac i))
    (ht : ∀ i, F (frac i) = P (frac i) ↔ frac i = α)
    (hc : ∀ i, width i * P (frac i) = q) (i : ι) :
    width i * F (frac i) ≤ q ∧ (width i * F (frac i) = q ↔ frac i = α) := by
  rw [← hc i]
  refine ⟨mul_le_mul_of_nonneg_left (hs i) (hw i).le, ?_⟩
  constructor
  · intro h
    exact (ht i).mp (mul_left_cancel₀ (hw i).ne' h)
  · intro h
    exact congrArg (fun z : ℝ => width i * z) ((ht i).mpr h)

variable [Fintype ι]

/-- Summing (12) also covers a sector with zero boundary mass. -/
theorem sectorSum
    (hπ : 0 < π₀)
    (hc : ∀ i, width i * F (frac i) ≤ q)
    (he : ∀ i, 0 ≤ energy i)
    (hb : ∀ i, mass i ≤ (width i * F (frac i) / π₀) * energy i) :
    (∑ i, mass i) ≤ (q / π₀) * ∑ i, energy i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (hb i).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hc i) hπ.le) (he i))

/-- The selected vector's quotient has the claimed lower bound. -/
theorem sectorRayleigh
    (hπ : 0 < π₀) (hq : 0 < q)
    (hc : ∀ i, width i * F (frac i) ≤ q)
    (he : ∀ i, 0 ≤ energy i)
    (hb : ∀ i, mass i ≤ (width i * F (frac i) / π₀) * energy i)
    (hm : 0 < ∑ i, mass i) :
    π₀ / q ≤ (∑ i, energy i) / ∑ i, mass i := by
  have h := sectorSum hπ hc he hb
  rw [div_mul_eq_mul_div] at h
  rw [div_le_div_iff₀ hq hm, mul_comm π₀, mul_comm _ q]
  exact (le_div_iff₀ hπ).mp h

/-- At equality every sector has the prescribed fraction and saturates
the local mass estimate. Strict positivity of energy is used only here. -/
theorem sectorRigidity
    (hπ : 0 < π₀)
    (hc : ∀ i, width i * F (frac i) ≤ q ∧ (width i * F (frac i) = q ↔ frac i = α))
    (he : ∀ i, 0 < energy i)
    (hb : ∀ i, mass i ≤ (width i * F (frac i) / π₀) * energy i)
    (heq : (∑ i, mass i) = (q / π₀) * ∑ i, energy i) (i : ι) :
    frac i = α ∧ width i * F α = q ∧ mass i = (q / π₀) * energy i := by
  have hle (j : ι) : mass j ≤ (q / π₀) * energy j :=
    (hb j).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hc j).1 hπ.le) (he j).le)
  have heqi : mass i = (q / π₀) * energy i := by
    refine le_antisymm (hle i) (le_of_not_gt fun hlt => ?_)
    have hl : (∑ j, mass j) < ∑ j, (q / π₀) * energy j :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
    rw [← Finset.mul_sum] at hl
    exact (ne_of_lt hl) heq
  have hi : width i * F (frac i) = q := by
    refine le_antisymm (hc i).1 (le_of_not_gt fun hlt => ?_)
    exact (ne_of_lt ((hb i).trans_lt (mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right hlt hπ) (he i)))) heqi
  have hf := (hc i).2.mp hi
  rw [hf] at hi
  exact ⟨hf, hi, heqi⟩

end Sector

end SteklovOdd
