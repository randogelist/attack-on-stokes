import CanonicalURH.M149Transfer.Spine.Threshold176

/-! Exact enumeration of the grid of (175) at slot k, with paper index k+1.
The codes and both rational coordinates use only finite arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace UniversalRHTransfer

/-- Translate a natural range to the closed integer interval [-n,n]. -/
def gridAxis176 (n : ℕ) : Finset ℤ :=
  (Finset.range (2*n+1)).image (fun i : ℕ => (i : ℤ) - (n : ℤ))

private theorem mem_gridAxis176 (n : ℕ) (a : ℤ) :
    a ∈ gridAxis176 n ↔ -(n : ℤ) ≤ a ∧ a ≤ (n : ℤ) := by
  simp only [gridAxis176, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · rintro ⟨hl,hu⟩
    exact ⟨(a + (n : ℤ)).toNat, by omega, by omega⟩

def gridCodes176 (k : ℕ) : Finset (ℤ × ℤ) :=
  gridAxis176 (2*(k+1)) ×ˢ gridAxis176 (3*(k+1))

def gridCoord176 (k : ℕ) (a : ℤ) : ℚ :=
  (a : ℚ) / (4 * ((k+1 : ℕ) : ℚ))

noncomputable section

def gridPoint176 (k : ℕ) (p : ℤ × ℤ) : ℂ :=
  ⟨(gridCoord176 k p.1 : ℝ), (gridCoord176 k p.2 : ℝ)⟩

theorem gridCoord176_mul (k : ℕ) (a : ℤ) :
    (gridCoord176 k a : ℝ) * (4 * ((k+1 : ℕ) : ℝ)) = (a : ℝ) := by
  unfold gridCoord176
  push_cast
  exact div_mul_cancel₀ _ (by positivity)

private theorem grid_bounds176 {x r D : ℝ} {a c : ℤ}
    (hD : 0 < D) (hx : x * D = (a : ℝ)) (hr : r * D = (c : ℝ)) :
    |x| ≤ r ↔ -c ≤ a ∧ a ≤ c := by
  rw [abs_le]
  constructor
  · rintro ⟨hl,hu⟩
    have hl' := mul_le_mul_of_nonneg_right hl hD.le
    have hu' := mul_le_mul_of_nonneg_right hu hD.le
    rw [neg_mul, hr, hx, ← Int.cast_neg] at hl'
    rw [hx, hr] at hu'
    exact ⟨Int.cast_le.mp hl', Int.cast_le.mp hu'⟩
  · rintro ⟨hl,hu⟩
    constructor
    · by_contra! h
      have hn := mul_lt_mul_of_pos_right h hD
      rw [neg_mul, hr, hx, ← Int.cast_neg] at hn
      exact (not_le_of_gt hn) (Int.cast_le.mpr hl)
    · by_contra! h
      have hn := mul_lt_mul_of_pos_right h hD
      rw [hx, hr] at hn
      exact (not_le_of_gt hn) (Int.cast_le.mpr hu)

private theorem grid_box176 (k : ℕ) (z : ℂ) (p : ℤ × ℤ)
    (hx : z.re * (4 * ((k+1 : ℕ) : ℝ)) = (p.1 : ℝ))
    (hy : z.im * (4 * ((k+1 : ℕ) : ℝ)) = (p.2 : ℝ)) :
    (|z.re| ≤ 1/2 ∧ |z.im| ≤ 3/4) ↔ p ∈ gridCodes176 k := by
  have hd : (0 : ℝ) < 4 * ((k+1 : ℕ) : ℝ) := by positivity
  have hr : (1/2 : ℝ) * (4 * ((k+1 : ℕ) : ℝ)) =
      (((2 * (k+1) : ℕ) : ℤ) : ℝ) := by push_cast; ring
  have hi : (3/4 : ℝ) * (4 * ((k+1 : ℕ) : ℝ)) =
      (((3 * (k+1) : ℕ) : ℤ) : ℝ) := by push_cast; ring
  rw [gridCodes176, Finset.mem_product, mem_gridAxis176, mem_gridAxis176]
  exact and_congr (grid_bounds176 hd hx hr) (grid_bounds176 hd hy hi)

theorem grid_iff_code176 (k : ℕ) (z : ℂ) :
    Grid (k+1) z ↔ ∃ p ∈ gridCodes176 k, gridPoint176 k p = z := by
  constructor
  · rintro ⟨hr,hi,a,b,ha,hb⟩
    refine ⟨(a,b), (grid_box176 k z (a,b) ha hb).mp ⟨hr,hi⟩, ?_⟩
    have hd : (0 : ℝ) < 4 * ((k+1 : ℕ) : ℝ) := by positivity
    apply Complex.ext
    · exact mul_right_cancel₀ hd.ne' ((gridCoord176_mul k a).trans ha.symm)
    · exact mul_right_cancel₀ hd.ne' ((gridCoord176_mul k b).trans hb.symm)
  · rintro ⟨p,hp,rfl⟩
    have hx := gridCoord176_mul k p.1
    have hy := gridCoord176_mul k p.2
    have h := (grid_box176 k (gridPoint176 k p) p hx hy).mpr hp
    exact ⟨h.1,h.2,p.1,p.2,hx,hy⟩

theorem gridCodes176_nonempty (k : ℕ) : (gridCodes176 k).Nonempty := by
  obtain ⟨p,hp,_⟩ := (grid_iff_code176 k _).mp (quarter_grid (k+1))
  exact ⟨p,hp⟩

theorem grid_forall176 (k : ℕ) (P : ℂ → Prop) :
    (∀ z, Grid (k+1) z → P z) ↔ ∀ p ∈ gridCodes176 k, P (gridPoint176 k p) := by
  constructor
  · intro h p hp
    exact h _ ((grid_iff_code176 k _).mpr ⟨p,hp,rfl⟩)
  · intro h z hz
    obtain ⟨p,hp,rfl⟩ := (grid_iff_code176 k z).mp hz
    exact h p hp

namespace Blocks
variable {L : ℕ} (B : Blocks L)

theorem score176_le_finite (k : ℕ) (a : ℝ) :
    B.score176 k ≤ a ↔
      ∀ p ∈ gridCodes176 k, B.value176 k (gridPoint176 k p) ≤ a := by
  rw [B.score176_le_iff]
  exact grid_forall176 k (fun z => B.value176 k z ≤ a)

theorem score176_finite (k : ℕ) :
    B.score176 k ≤ 1 ↔ ∀ p ∈ gridCodes176 k,
      margin (gridPoint176 k p) ^ (2*L) ≤ B.kernel176 k (gridPoint176 k p) := by
  rw [B.score176_le_finite]
  constructor
  · intro h p hp
    have hv := h p hp
    unfold value176 at hv
    simpa only [one_mul] using (div_le_iff₀ (B.kernel176_pos k _)).mp hv
  · intro h p hp
    unfold value176
    exact (div_le_iff₀ (B.kernel176_pos k _)).mpr (by rw [one_mul]; exact h p hp)

/-- The supremum in r2 is attained by an actual pair of bounded integers. -/
theorem score176_attained (k : ℕ) :
    ∃ p ∈ gridCodes176 k, B.score176 k = B.value176 k (gridPoint176 k p) := by
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image (gridCodes176 k)
    (fun p => B.value176 k (gridPoint176 k p)) (gridCodes176_nonempty k)
  exact ⟨p,hp,le_antisymm ((B.score176_le_finite k _).mpr hmax)
    ((B.score176_le_finite k _).mp le_rfl p hp)⟩

end Blocks
end
end UniversalRHTransfer
