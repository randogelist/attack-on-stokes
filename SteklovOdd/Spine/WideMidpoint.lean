import Spine.SharpProfile
import Spine.CosineChord
import Spine.MatrixCurvature

/-! A genuine midpoint inequality on a two-dimensional region of arc
fractions and the first nonempty grid of finite-vector tests. -/

namespace SteklovOdd

open Set

theorem oddCosRecip_wide_midpoint {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hs : 1 ≤ x + z) (hd : 1 / 2 ≤ z - x) :
    oddCosRecip x + oddCosRecip z < 2 * oddCosRecip ((x + z) / 2) := by
  have hm : (x + z) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hs], by linarith only [hx.2, hz.2]⟩
  have hu := add_le_add (oddCosRecip_sharper_bound hx) (oddCosRecip_sharper_bound hz)
  exact (hu.trans_lt (cosine_chord_gap hx hz hs hd)).trans_le
    (mul_le_mul_of_nonneg_left (oddCosRecip_sandwich hm).1 zero_lt_two.le)

theorem oddCosRecip_quarters :
    oddCosRecip (1 / 4) + oddCosRecip (3 / 4) < 2 * oddCosRecip (1 / 2) := by
  have h := oddCosRecip_wide_midpoint (x := 1 / 4) (z := 3 / 4)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  rw [show ((1 : ℝ) / 4 + 3 / 4) / 2 = 1 / 2 by ring] at h
  exact h

theorem uniformGridPass_four : UniformGridPass 4 := by
  intro i hi hin
  have he : i = 1 := by omega
  subst i
  have hx := meshPoint_interior (n := 4) (i := 1) (by decide) (by decide)
  have hy := meshPoint_interior (n := 4) (i := 2) (by decide) (by decide)
  have hz := meshPoint_interior (n := 4) (i := 3) (by decide) (by decide)
  have h : oddCosRecip (meshPoint 4 1) + oddCosRecip (meshPoint 4 3) ≤
      2 * oddCosRecip (meshPoint 4 2) := by
    simp only [meshPoint, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : ℝ) / 4 = 1 / 2 by ring]
    exact oddCosRecip_quarters.le
  have hw := midpoint_matrix_witness (N := 4 ^ 3) (by decide) hx hy hz h
  rw [Nat.cast_pow] at hw
  exact hw

theorem gridPass_through_four {n : ℕ} (hn : n ≤ 4) : GridPass n := by
  rcases hn.lt_or_eq with h | rfl
  · intro i hi hin
    omega
  · exact uniformGridPass_four.gridPass

end SteklovOdd
