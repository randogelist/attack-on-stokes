import RHRed.GIGAGP_E01.Spine.Shared
import RHRed.GIGAGP.Spine.TableProduct

/-!
GIGA_GP E01 · CompactRows
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The rounded table and the denominator use only the common definitions.
-/

set_option autoImplicit true

namespace GPArithmetic
open Finset Real
noncomputable section
variable {Q : Parameters} (D : Data Q)

def gpIndexSet : Finset ℕ := insert D.N D.nonsplitPrimes

lemma gpIndexSet_prime {p : ℕ} (h : p ∈ gpIndexSet D) : Nat.Prime p := by
  rcases mem_insert.mp h with rfl | hp
  · exact D.N_prime
  · exact (mem_filter.mp hp).2.1

lemma gpIndexPower_off (nt p : ℕ) (h : p ∉ gpIndexSet D) :
    D.gpIndexPower nt p = 0 := by
  simp only [gpIndexSet, mem_insert, not_or] at h
  simp [Data.gpIndexPower, Data.allowedLoss, h.1, h.2]

open Data in
/-- For fixed embedding count n this set works for every translate count.
The four finite supports come from the valuations in rowBudget. -/
def gpTableSupport (n : ℕ) : Finset ℕ :=
  let X := (exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose
  let L := (2 * D.b₁).factorial * (∏ k ∈ Ioc (D.b₁ - 30 * D.h₂ ^ 3)
    (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3
  let K := n * D.rowDim * D.m * (D.r + D.k) * D.h₂ ^ 27
  ((((gpIndexSet D ∪ range (Nat.log 2 K + 1)) ∪ D.chosenGroupOrder.factorization.support) ∪
    X.factorization.support) ∪ D.gProd.factorization.support) ∪ L.factorization.support

/-- Unrounded projection in units of log p. It has no translate parameter. -/
def gpUnits (p : ℕ) : ℝ :=
  (D.rowDim : ℝ) * D.m * ((D.r : ℝ) + D.k) * (rowBudget D p : ℝ)

/-- Independent multipliers for projection and index. Use (0,t) for the
denominator, (n,0) for projection, and (n,n*t) for the certificate. -/
theorem gp_rounded_table (n t : ℕ) :
    ∃ κ : ℕ →₀ ℕ, κ.support ⊆ gpTableSupport D n ∧ (∀ p ∈ κ.support, Nat.Prime p) ∧
      ∀ p : ℕ, κ p = (if p.Prime then ⌊(n : ℝ) * gpUnits D p⌋₊ else 0) +
        2 * D.gpIndexPower t p := by
  let f (p : ℕ) := (if p.Prime then ⌊(n : ℝ) * gpUnits D p⌋₊ else 0) + 2 * D.gpIndexPower t p
  have prime (p : ℕ) (h : f p ≠ 0) : p.Prime := by
    by_contra hn
    simp [f, hn, gpIndexPower_off D t p (mt (gpIndexSet_prime D) hn)] at h
  have hs (p : ℕ) (h : f p ≠ 0) : p ∈ gpTableSupport D n := by
    have hp := prime p h
    by_contra hn
    simp only [gpTableSupport, mem_union, mem_range, not_or, not_lt] at hn
    rcases hn with ⟨⟨⟨⟨⟨hi, hk⟩, hM⟩, hX⟩, hg⟩, hL⟩
    have v {a : ℕ} (ha : p ∉ a.factorization.support) : padicValNat p a = 0 :=
      (Nat.factorization_def a hp).symm.trans (Finsupp.notMem_support_iff.mp ha)
    have hb : (rowBudget D p : ℝ) = (D.h₂ : ℝ)^27 * (1 / 2)^p := by
      simp [rowBudget, crudeUnit, _root_.loss, lambdaLoss, v hM, v hX, v hg, v hL]
    let K := n * D.rowDim * D.m * (D.r + D.k) * D.h₂ ^ 27
    have e : (n : ℝ) * gpUnits D p = (K : ℝ) * (1 / 2)^p := by
      simp only [gpUnits, hb, K, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, mul_assoc]
    apply h
    simp only [f, if_pos hp, gpIndexPower_off D t p hi, mul_zero, add_zero, Nat.floor_eq_zero, e]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  exact ⟨Finsupp.onFinset _ f hs, Finsupp.support_onFinset_subset,
    fun p hp => prime p (Finsupp.mem_support_iff.mp hp), fun _ => rfl⟩

set_option autoImplicit false
open LinearMap Submodule LevelPlaces.LevelForm

/-- For the short rows, a single integer encodes all local exponents.
The cost used for the volume inequality is half its logarithm. -/
theorem gp_index_den {l nt : ℕ} {y : Fin l → D.rows} {δ : ℝ} (I : D.GPIndexLe y nt δ) :
    ∃ B : ℕ, B ≠ 0 ∧ (∀ p, B.factorization p = 2 * D.gpIndexPower nt p) ∧
      D.IndexLe y (log (B : ℝ) / 2) := by
  obtain ⟨η, _, hη, he⟩ := gp_rounded_table D 0 nt
  have hv (p : ℕ) : η p = 2 * D.gpIndexPower nt p := by simp [he p]
  refine ⟨C η, C_ne_zero hη, fun p => by rw [factorization_C hη, hv],
    D.gpIndex nt, fun U => ?_, I.2⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, Finset.mul_sum,
    log_nat_eq_sum_factorization, factorization_C hη, Finsupp.sum_of_support_subset η
      (show η.support ⊆ U ∪ η.support from subset_union_right)
      (fun p t : ℕ => (t : ℝ) * log p) (by simp)]
  simp only [hv, Data.gpIndex, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ =>
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p))

end
end GPArithmetic
