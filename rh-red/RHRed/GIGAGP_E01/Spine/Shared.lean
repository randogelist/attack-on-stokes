import RHRed.GIGAGP_E01.Spine.Short
import RHRed.GIGAGP.Spine.TableProduct
import Mathlib.Algebra.Order.Floor.Semiring

/-!
GIGA_GP E01 · Shared
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The two proof paths use identical definitions for all charged quantities.
-/

set_option autoImplicit true

namespace Data
open Finset Real
variable {P : Parameters}

noncomputable def gpJet (D : Data P) := ∑ τ, D.jetSize (D.w 0 τ)

noncomputable def gpLiftArch (D : Data P) : ℝ :=
  D.rowDim * (2 * (D.r * D.B₀) + D.k * (3 * D.B₀ - D.gpJet))

end Data

namespace GPArithmetic
open Finset Real
noncomputable section
variable {Q : Parameters} (D : Data Q)

def gpLoose (p : ℕ) : ℝ := rowBudget D p * log p
def gpProjection (p : ℕ) : ℝ :=
  (D.rowDim : ℝ) * D.m * ((D.r : ℝ) + D.k) * gpLoose D p
def gpTableCost (nt p : ℕ) : ℝ := 2 * D.gpIndex nt p + gpProjection D p

def gpPrimes := (range ⌈D.x₁⌉₊).filter Nat.Prime
def gpExponent (p : ℕ) := ⌈2 * (D.rowDim : ℝ) * D.m * D.k * D.forcedPart p⌉₊
def gpPplus : ℂ := ∏ p ∈ gpPrimes D, (p : ℂ) ^ gpExponent D p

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

end
end GPArithmetic
