import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.Spine.Abel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Tower

/-!
# O02. Return from the prime count to the frozen weighted premise

Choose 1/2 < b < a before fixing the field-dependent bound. One
logarithm comes from the count. The other comes from Abel summation.
The final floor and the initial interval together cost at most three.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02

open SplitPNT

variable (K : Type) [Field K] [NumberField K]

theorem weighted_lower (h : PowerCount K) {a : ℝ} (ha : 1/2 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 2 ≤ N →
      (N : ℝ) - 2 - D * (N : ℝ) ^ a ≤ weighted K N := by
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨B, hB, hE⟩ := discrepancy_bound K h hb
  have ht := sub_pos.mpr hba
  refine ⟨2 * B * (1 / (a - b)), by positivity, ?_⟩
  intro N hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : ∀ n : ℕ, 2 ≤ n → n ≤ N → |discrepancy K n| ≤ B * (N : ℝ) ^ b := by
    intro n hn hle
    have hc : (n : ℝ) ≤ N := by exact_mod_cast hle
    exact (hE n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) hc hb0) hB)
  have hab := abel_lower K hN he
  have hl := mul_le_mul_of_nonneg_left (absorb_log hpos hba)
    (show 0 ≤ 2 * B by positivity)
  linarith only [hab, hl]

/-- At real x the frozen sum stops at floor x, inclusive. -/
theorem sharp_of_power_count (h : PowerCount K) {a : ℝ} (ha : 1/2 < a) :
    SharpAt K a := by
  obtain ⟨D, hD, hlow⟩ := weighted_lower K h ha
  refine ⟨D + 3, 2, by linarith, le_rfl, ?_⟩
  intro x hx
  have ha0 : 0 ≤ a := by linarith
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hp := Real.one_le_rpow (show 1 ≤ x by linarith) ha0
  have hcost := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg ⌊x⌋₊)
      (Nat.floor_le (show 0 ≤ x by linarith)) ha0) hD
  change x - (D + 3) * x ^ a ≤ weighted K ⌊x⌋₊
  linarith only [hlow _ hfloor, Nat.lt_floor_add_one x, hp, hcost]

theorem sharp_of_count (h : IdentityCount K) {a : ℝ} (ha : 1/2 < a) :
    SharpAt K a :=
  sharp_of_power_count K (power_of_count K h) ha

theorem sharp_of_strict (h : StrictCount K) {a : ℝ} (ha : 1/2 < a) :
    SharpAt K a :=
  sharp_of_power_count K (power_of_strict K h) ha

/-- The arithmetic estimate supplies every positive integer Riesz cutoff
at each exponent strictly above 1/2. The tower need not be chosen here. -/
theorem all_riesz_of_arithmetic [IsGalois ℚ K] (h : ArithmeticCount K)
    {a : ℝ} (ha : 1/2 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 0 < N →
      (N : ℝ) / 2 - B * (N : ℝ) ^ a ≤ riesz (fieldWeight K) N :=
  sharp_riesz K (by linarith) (sharp_of_count K ((arithmetic_iff_count K).mp h) ha)

/-- In particular, the arithmetic input gives the frozen exponent at
every qualifying level, even though the capstone needs only cofinality. -/
theorem fourth_of_count (h : IdentityCount K) {a : ℝ} (ha : 1/2 < a) :
    FourthAt K a :=
  sharp_fourth K (by linarith) (sharp_of_count K h ha)

/-- Cofinal availability is enough. All data refer to the same tower. -/
theorem split_of_cofinal_counts {T : Tower}
    (h : UnboundedLevels (fun j => IdentityCount (T.stage j).K)) :
    CX_PNT_SPLIT T := by
  intro J
  obtain ⟨j, hJ, hj, hc⟩ := h J
  exact ⟨j, hJ, hj, sharp_of_count (T.stage j).K hc (exponent_range hj).1⟩

theorem O02_of_cofinal_counts {T : Tower}
    (h : UnboundedLevels (fun j => IdentityCount (T.stage j).K)) :
    CX_PNT_SPLIT_FOURTH T :=
  fourth_of_split (split_of_cofinal_counts h)

/-- The strict convention provides an independent entry to the same root. -/
theorem O02_of_strict_counts {T : Tower}
    (h : UnboundedLevels (fun j => StrictCount (T.stage j).K)) :
    CX_PNT_SPLIT_FOURTH T := by
  apply fourth_of_split
  intro J
  obtain ⟨j, hJ, hj, hc⟩ := h J
  exact ⟨j, hJ, hj, sharp_of_strict (T.stage j).K hc (exponent_range hj).1⟩

theorem cofinal_counts (T : Tower) (h : CX_CHEBOTAREV_IDENTITY) :
    UnboundedLevels (fun j => IdentityCount (T.stage j).K) := by
  intro J
  exact ⟨max J 3, le_max_left _ _, le_max_right _ _,
    (arithmetic_iff_count (T.stage (max J 3)).K).mp (h (T.stage (max J 3)).K)⟩

/-- Single external arithmetic premise. No field completion, discard
bound, automorphic family, or additional realization is a parameter. -/
theorem O02_of_identity_count (T : Tower) (h : CX_CHEBOTAREV_IDENTITY) :
    CX_PNT_SPLIT_FOURTH T :=
  O02_of_cofinal_counts (cofinal_counts T h)

end Secondgen.Admission.OddURH.O02

end
