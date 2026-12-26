import HLChan.Composite194.Spine.RationalRow
import HLChan.Composite194.Spine.Translation

/-! Pointwise comparison and disjointness of the rough and crossing weights. -/

set_option autoImplicit false

open MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.ChanEndpoints

namespace MasterPackage.HardyLittlewood.Composite194

private theorem rough_entry_prime {x n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range x) (hn : 1 ≤ n) (hnx : n ≤ x)
    (hr : cut x < (tupleProduct s n).minFac) {i : ℕ} (hi : i ∈ s) :
    (n + 1 + i).Prime := by
  by_contra hnp
  have hix := Finset.mem_range.mp (hs hi)
  have hp := Nat.minFac_prime (show n + 1 + i ≠ 1 by omega)
  have hd : n + 1 + i ∣ tupleProduct s n :=
    Finset.dvd_prod_of_mem (fun j => n + 1 + j) hi
  have hle : (n + 1 + i).minFac ≤ cut x :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hnp).trans (by omega))
  exact (not_le.mpr hr) ((Nat.minFac_le_of_dvd hp.two_le
    (dvd_trans (Nat.minFac_dvd _) hd)).trans hle)

/-- On a rough tuple the surviving logarithms are exactly von Mangoldt
weights. Elsewhere the rough weight vanishes. -/
theorem rough_dominated {k x n : ℕ} {s : Finset ℕ} (hs : s ∈ box k x)
    (hn : n ∈ Finset.Icc 1 x) :
    ChanEndpoints.roughWeight s x n ≤
      (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1) := by
  obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨hn₁, hnx⟩ := Finset.mem_Icc.mp hn
  have hpos : 0 ≤ ∏ i ∈ s, ArithmeticFunction.vonMangoldt (n + 1 + i) :=
    Finset.prod_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [mangoldt_forms]
  by_cases hr : cut x < (tupleProduct s n).minFac
  · rw [roughWeight, if_pos hr, mul_one, weight]
    by_cases hc : cut x < n
    · rw [if_pos hc]
      apply le_of_eq
      symm
      exact Finset.prod_congr rfl fun _ hi =>
        ArithmeticFunction.vonMangoldt_apply_prime (rough_entry_prime hsub hn₁ hnx hr hi)
    · rw [if_neg hc]
      exact hpos
  · rw [roughWeight, if_neg hr, mul_zero]
    exact hpos

/-- The rational crossing coefficient vanishes on the rough support. -/
theorem crossing_vanishes_on_rough (s : Finset ℕ) (x n : ℕ)
    (h : ChanEndpoints.roughWeight s x n ≠ 0) :
    ratCrossing (ChanEndpoints.cut x) (ChanEndpoints.tupleProduct s n) = 0 := by
  have hr : cut x < (tupleProduct s n).minFac := by
    by_contra hn
    apply h
    rw [roughWeight, if_neg hn, mul_zero]
  rw [ratCrossing, if_neg (not_le.mpr hr)]

end MasterPackage.HardyLittlewood.Composite194
