import HLChan.Composite194.Spine.Norm
import HLChan.Composite194.Spine.Translation

/-!
For an integer greater than one, fewer than two distinct prime factors
force a prime power. Each such shifted argument contributes at least log 2.
-/

set_option autoImplicit false
noncomputable section

open MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

theorem mangoldt_lower_of_one_factor {m : ℕ} (hm : 1 < m)
    (hω : m.primeFactors.card < 2) :
    Real.log 2 ≤ ArithmeticFunction.vonMangoldt m := by
  have hp : IsPrimePow m := by
    by_contra h
    have hcard : 1 < m.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hm).mp h)
    omega
  rw [ArithmeticFunction.vonMangoldt_apply, if_pos hp]
  apply Real.log_le_log (by norm_num)
  exact_mod_cast (Nat.minFac_prime hm.ne').two_le

theorem product_lower_of_single {k n : ℕ} {s : Finset ℕ}
    (hn : 1 ≤ n) (hc : s.card = k)
    (h : ∀ i ∈ s, (n + 1 + i).primeFactors.card < 2) :
    gain k ≤ (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1) := by
  rw [mangoldt_forms]
  calc
    gain k = ∏ _i ∈ s, Real.log 2 := by rw [Finset.prod_const, hc, gain]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => Real.log_nonneg (by norm_num)) ?_
      intro i hi
      exact mangoldt_lower_of_one_factor (by omega) (h i hi)

end MasterPackage.HardyLittlewood.Composite194
