import Spine.BandMass
import Spine.BandSplit
import Spine.BandProfile
import Spine.BandVariation
import Spine.CosineBound

/-! Uniform approximation of the full variational profile. The error
depends on the first omitted frequency alone, even at small arc lengths. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem bandProfile_pos {N : ℕ} (hN : 0 < N) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bandProfile N α := by
  have hs : (Finsupp.single 0 (1 : ℝ) : ℕ →₀ ℝ).support ⊆ Finset.range N := by
    simpa using hN
  refine lt_of_lt_of_le ?_ (bandRatio_le_bandProfile hs α)
  rw [bandRatio, cosine_single_energy]
  exact div_pos (oddCos_single_mass_pos ha) Real.pi_pos

theorem bandProfile_variation (N : ℕ) {α β : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hb : β ∈ Set.Ioo (0 : ℝ) 1) (hab : α ≤ β) :
    bandProfile N β ≤ bandProfile N α + 2 * (N : ℝ) * (β - α) := by
  have hd : 0 ≤ 2 * (N : ℝ) * (β - α) :=
    mul_nonneg (mul_nonneg zero_lt_two.le (Nat.cast_nonneg N))
      (sub_nonneg.mpr hab)
  apply bandProfile_le_of_mass (add_nonneg (bandProfile_nonneg N α) hd)
  intro a hs
  rw [add_mul]
  exact (band_mass_variation ha hb hab hs).trans (add_le_add (mass_le_bandProfile hs α) le_rfl)

/-- The first omitted odd frequency costs at least 2N+1 per unit mass.
The two energy budgets add exactly, while the restricted masses need
only the weighted square inequality. -/
theorem oddCosRecip_le_bandProfile {N : ℕ} (hN : 0 < N)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip α ≤ bandProfile N α + 1 / (2 * (N : ℝ) + 1) := by
  have hc := bandProfile_pos hN ha
  have hd : 0 < 1 / (2 * (N : ℝ) + 1) :=
    one_div_pos.mpr (add_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hN)) one_pos)
  have hΓ : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  apply oddCosRecip_le_of_mass ha (add_pos hc hd)
  intro a
  rw [energy_band_split N a]
  exact band_mass_le hΓ (eval_band_split N a) hc hd
    (mass_le_bandProfile (lowBand_support N a) α) (highBand_mass_le hΓ N a)

theorem oddCosRecip_band_error {N : ℕ} (hN : 0 < N)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    |oddCosRecip α - bandProfile N α| ≤ 1 / (2 * (N : ℝ) + 1) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (bandProfile_le_oddCosRecip N ha))]
  linarith only [oddCosRecip_le_bandProfile hN ha]

theorem oddCosRecip_variation {N : ℕ} (hN : 0 < N) {α β : ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hb : β ∈ Set.Ioo (0 : ℝ) 1) (hab : α ≤ β) :
    oddCosRecip β - oddCosRecip α ≤
      2 * (N : ℝ) * (β - α) + 1 / (2 * (N : ℝ) + 1) := by
  linarith only [oddCosRecip_le_bandProfile hN hb, bandProfile_variation N ha hb hab,
    bandProfile_le_oddCosRecip N ha]

/-- Monotonicity saves one tail term in the two-point estimate. -/
theorem oddCosRecip_modulus {N : ℕ} (hN : 0 < N) {α β : ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hb : β ∈ Set.Ioo (0 : ℝ) 1) :
    |oddCosRecip β - oddCosRecip α| ≤
      2 * (N : ℝ) * |β - α| + 1 / (2 * (N : ℝ) + 1) := by
  have aux {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
      (h : x ≤ y) : |oddCosRecip y - oddCosRecip x| ≤
        2 * (N : ℝ) * |y - x| + 1 / (2 * (N : ℝ) + 1) := by
    have hm := oddCosRecip_monotone ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ h
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr h)]
    exact oddCosRecip_variation hN hx hy h
  rcases le_total α β with h | h
  · exact aux ha hb h
  · rw [abs_sub_comm, abs_sub_comm β α]
    exact aux hb ha h

end SteklovOdd
