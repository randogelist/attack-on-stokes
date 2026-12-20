import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Endpoint
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Cell

/-! # The finite arithmetic window (110)–(112)
The last site k^4 is used in the cell with left endpoint k^4 - 1.
All quantities in this module are rational. -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

def energy (k : ℕ) : ℚ := window (k^3) (k^4) (meanValue (k^3))

def diagonal (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k^3), window (k^3) (k^4) (coord (k^3) i)

def cross (k : ℕ) : ℚ := energy k - diagonal k

theorem energy_nonneg (k : ℕ) : 0 ≤ energy k :=
  window_nonneg _ _ _

theorem diagonal_nonneg (k : ℕ) : 0 ≤ diagonal k :=
  Finset.sum_nonneg fun _ _ => window_nonneg _ _ _

theorem cross_eq_pairs (k : ℕ) :
    cross k = ∑ i ∈ Finset.range (k^3), ∑ j ∈ (Finset.range (k^3)).erase i,
      windowPair (k^3) (k^4) (coord (k^3) i) (coord (k^3) j) :=
  window_cross (Finset.range (k^3)) (coord (k^3)) (k^3) (k^4)

theorem diagonal_le {k : ℕ} (hk : 2 ≤ k) :
    diagonal k ≤ 1 / 4 - 1 / (4 * (k : ℚ)) := by
  have hn : 8 ≤ k^3 := by
    simpa using Nat.pow_le_pow_left hk 3
  have hl : k^3 ≤ k^4 := Nat.pow_le_pow_right (by omega : 0 < k) (by decide)
  have he := window_diagonal_le (Finset.range (k^3)) (coord (k^3))
    (show 0 < k^3 by omega) hl (fun _ hm _ => coord_sq_sum hn hm)
  have hk' : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
  refine he.trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_pow]
  field_simp [hk'.ne'] <;> ring

theorem diagonal_lt {k : ℕ} (hk : 2 ≤ k) : diagonal k < 1 / 4 := by
  have hk' : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
  exact (diagonal_le hk).trans_lt (sub_lt_self _ (by positivity))

theorem cross_bounds {k : ℕ} (hk : 2 ≤ k) :
    -(1 / 4 : ℚ) < cross k ∧ cross k ≤ energy k := by
  unfold cross
  exact ⟨by linarith only [diagonal_lt hk, energy_nonneg k], sub_le_self _ (diagonal_nonneg k)⟩

theorem energy_le_cross {k : ℕ} (hk : 2 ≤ k) :
    energy k ≤ 1 / 4 + max 0 (cross k) := by
  have hx := le_max_right (0 : ℚ) (cross k)
  unfold cross at hx ⊢
  linarith only [diagonal_lt hk, hx]

/-- WX-01. No assertion of this estimate is made here. -/
def SparseBound : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, max 2 j ≤ k ∧ (max 0 (cross k)) ^ j ≤ (k : ℚ)

theorem sparse_of_nonpos (h : ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧ cross k ≤ 0) :
    SparseBound := by
  intro j hj
  obtain ⟨k, hk, hx⟩ := h (max 2 j)
  refine ⟨k, hk, ?_⟩
  rw [max_eq_left hx, zero_pow (show j ≠ 0 by omega)]
  exact Nat.cast_nonneg _

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
