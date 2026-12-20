import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Window

/-! # Removing the diagonal and absorbing fixed constants
The larger exponent is chosen before the arithmetic witness k. No uniformity
in that witness and no estimate at intermediate k are needed. -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

def SmallWindows : Prop :=
  ∀ (j M : ℕ) (C : ℚ), 1 ≤ j → 0 < C →
    ∃ k : ℕ, max 2 M ≤ k ∧ C * (1 + energy k) ^ j < (k : ℚ)

theorem smallWindows_of_sparse (h : SparseBound) : SmallWindows := by
  intro j M C hj hC
  obtain ⟨B, hB⟩ := exists_nat_gt ((C * 3^j)^2)
  let J := 2*j + M + B
  obtain ⟨k, hk, hx⟩ := h J (by unfold J; omega)
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hJ : J ≤ k := (le_max_right _ _).trans hk
  have hjJ : j * 2 ≤ J := by unfold J; omega
  have hk0 : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hc : (C * 3^j)^2 < (k : ℚ) :=
    hB.trans_le (Nat.cast_le.mpr (by unfold J at hJ; omega))
  let t := max 1 (max 0 (cross k))
  have ht : (1 : ℚ) ≤ t := le_max_left _ _
  have htJ : t^J ≤ (k : ℚ) := by
    unfold t
    rcases le_total (max 0 (cross k)) 1 with hu | hu
    · rw [max_eq_left hu, one_pow]
      exact hk1
    · rwa [max_eq_right hu]
  have hs : (t^j)^2 ≤ (k : ℚ) := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ ht hjJ).trans htJ
  have he : 1 + energy k ≤ 3 * t := by
    have hu : max 0 (cross k) ≤ t := le_max_right _ _
    linarith only [ht, hu, energy_le_cross hk2]
  have hb : ((C * 3^j) * t^j)^2 < (k : ℚ)^2 := by
    rw [mul_pow, pow_two (k : ℚ)]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hc hk0)
  refine ⟨k, max_le hk2 (by unfold J at hJ; omega), ?_⟩
  calc
    _ ≤ C * (3 * t)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one (energy_nonneg k)) he j) hC.le
    _ = (C * 3^j) * t^j := by rw [mul_pow, mul_assoc]
    _ < (k : ℚ) := lt_of_not_ge fun hn => (not_le_of_gt hb) (pow_le_pow_left₀ hk0.le hn 2)

theorem sparse_iff_smallWindows : SparseBound ↔ SmallWindows := by
  refine ⟨smallWindows_of_sparse, ?_⟩
  intro h j hj
  obtain ⟨k, hk, he⟩ := h j j 1 hj zero_lt_one
  rw [one_mul] at he
  have hu : max 0 (cross k) ≤ energy k :=
    max_le (energy_nonneg k) (cross_bounds ((le_max_left _ _).trans hk)).2
  exact ⟨k, hk, (pow_le_pow_left₀ (le_max_left _ _)
    (hu.trans (le_add_of_nonneg_left zero_le_one)) j).trans he.le⟩

/-- The arithmetic part of the first test of (116), at an arbitrary height. -/
def HeightTest (m j k : ℕ) : Prop :=
  ((j : ℚ) * (1 + ((2 : ℚ)^m)^2) * (4 + ((2 : ℚ)^m)^2) *
    (5 * energy k + 5/8))^j ≤ (k : ℚ)^3

theorem heightTest_of_sparse (h : SparseBound) (m j M : ℕ) (hj : 1 ≤ j) :
    ∃ k : ℕ, max 2 M ≤ k ∧ HeightTest m j k := by
  let A := (j : ℚ) * (1 + ((2 : ℚ)^m)^2) * (4 + ((2 : ℚ)^m)^2)
  have hj' : 0 < (j : ℚ) := Nat.cast_pos.mpr hj
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨k, hk, he⟩ := smallWindows_of_sparse h j M ((A * 5)^j) hj (by positivity)
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h0 := energy_nonneg k
  refine ⟨k, hk, ?_⟩
  change (A * (5 * energy k + 5/8))^j ≤ _
  calc
    _ ≤ (A * (5 * (1 + energy k)))^j :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) ha.le) j
    _ = (A * 5)^j * (1 + energy k)^j := by rw [← mul_assoc, mul_pow]
    _ ≤ (k : ℚ) := he.le
    _ ≤ (k : ℚ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hk1 (show 1 ≤ 3 by decide)

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
