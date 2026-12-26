import Spine.DiscreteSecant
import Spine.MeshConcavity
import Mathlib.Tactic.Ring

/-! Second-difference errors of order n⁻³ can be removed without
differentiating a limit of maximizing vectors. -/

namespace SteklovOdd

open Filter Set

theorem meshPoint_interior {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    meshPoint n i ∈ Ioo (0 : ℝ) 1 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hi.trans hin)
  exact ⟨div_pos (Nat.cast_pos.mpr hi) hn, (div_lt_one hn).mpr (Nat.cast_lt.mpr hin)⟩

theorem mesh_increment (n i : ℕ) :
    meshPoint n (i + 1) - meshPoint n i = 1 / (n : ℝ) := by
  simp only [meshPoint, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]

theorem mesh_midpoint_of_concave {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioo 0 1) f)
    {n i : ℕ} (hi : 0 < i) (hin : i + 2 < n) :
    f (meshPoint n i) + f (meshPoint n (i + 2)) ≤ 2 * f (meshPoint n (i + 1)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : meshPoint n (i + 2) - meshPoint n (i + 1) = 1 / (n : ℝ) :=
    mesh_increment n (i + 1)
  have hp := one_div_pos.mpr hn
  have h₁ : meshPoint n i < meshPoint n (i + 1) :=
    sub_pos.mp (by rw [mesh_increment]; exact hp)
  have h₂ : meshPoint n (i + 1) < meshPoint n (i + 2) :=
    sub_pos.mp (by rw [he]; exact hp)
  have h := hc.slope_anti_adjacent (meshPoint_interior hi (by omega : i < n))
    (meshPoint_interior (by omega) hin) h₁ h₂
  rw [he, mesh_increment, div_le_div_iff_of_pos_right hp] at h
  linarith only [h]

theorem correctedMesh_difference (f : ℝ → ℝ) (n i : ℕ) :
    correctedMesh f n i + correctedMesh f n (i + 2) - 2 * correctedMesh f n (i + 1) =
      f (meshPoint n i) + f (meshPoint n (i + 2)) - 2 * f (meshPoint n (i + 1)) -
        2 / (n : ℝ) ^ 3 := by
  simp only [correctedMesh, meshPoint, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    div_eq_mul_inv, ← inv_pow]
  ring

/-- Only adjacent triples strictly inside the interval are used.
The quadratic correction vanishes as the grid is refined. -/
theorem concaveOn_of_mesh_error {f : ℝ → ℝ} (hc : ContinuousOn f (Ioo (0 : ℝ) 1))
    (h : ∀ M : ℕ, ∃ n ≥ M, ∀ i : ℕ, 0 < i → i + 2 < n →
      f (meshPoint n i) + f (meshPoint n (i + 2)) ≤
        2 * f (meshPoint n (i + 1)) + 2 / (n : ℝ) ^ 3) :
    ConcaveOn ℝ (Ioo 0 1) f := by
  apply concaveOn_of_mesh_secants hc
  intro M
  obtain ⟨n, hMn, hn⟩ := h M
  refine ⟨n, hMn, ?_⟩
  have hmid (i : ℕ) (hi : 0 < i) (hin : i + 2 < n) :
      correctedMesh f n i + correctedMesh f n (i + 2) ≤ 2 * correctedMesh f n (i + 1) := by
    apply sub_nonpos.mp
    rw [correctedMesh_difference]
    linarith only [hn i hi hin]
  intro i j k hi hij hjk hk
  have hs := discrete_secant (correctedMesh f n) hmid hi hij hjk hk
  unfold meshPoint
  rw [← sub_div, ← sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

end SteklovOdd
