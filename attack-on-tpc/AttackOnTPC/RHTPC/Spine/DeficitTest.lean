import AttackOnTPC.RHTPC.Spine.Reverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The reverse test uses the sum of the negative integer discrepancies. -/
set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def deficit (X : ℕ) : ℝ := ∑ m ∈ Finset.Icc 2 X, max 0 (-U m)

def deficitCap (X : ℕ) : ℝ :=
  2 * (X : ℝ)^5 * (1 + 2 * H ((X+2)^2)^3)

/-- This remains an analytic proof obligation, independent of CX. -/
def DeficitTest : Prop :=
  ¬ _root_.RiemannHypothesis →
    ∀ᶠ X : ℕ in atTop, deficitCap X < (deficit X)^2

theorem deficit_sq_le (X : ℕ) : (deficit X)^2 ≤ (X : ℝ) * B X := by
  have hc : ((Finset.Icc 2 X).card : ℝ) ≤ (X : ℝ) := by
    rw [Nat.card_Icc]
    exact Nat.cast_le.mpr (by omega)
  have he : 0 ≤ negativeEnergy X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (deficit X)^2 ≤ ((Finset.Icc 2 X).card : ℝ) * negativeEnergy X := by
    simpa only [deficit, negativeEnergy, one_mul, one_pow, Finset.sum_const,
      nsmul_eq_mul, mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 X) (fun _ => (1 : ℝ))
        (fun m => max 0 (-U m)))
  exact hs.trans (mul_le_mul hc (negativeEnergy_le X) he (Nat.cast_nonneg X))

theorem deficit_at_twin (cx : CX_RH_TPC_MIXED_SIEVE) :
    ∀ᶠ X : ℕ in atTop, TwinAt X → (deficit X)^2 ≤ deficitCap X := by
  filter_upwards [cx_twin_upper cx, eventually_ge_atTop (2 : ℕ)] with X hb h2
  intro ht
  have hx2 : (2 : ℝ) ≤ X := by exact_mod_cast h2
  have hH := pow_nonneg (divisor_H_nonneg ((X+2)^2)) 3
  have hr : |R X| ≤ (2 * (X : ℝ)) * H ((X+2)^2)^3 :=
    (abs_R_le X).trans (mul_le_mul_of_nonneg_right (by linarith only [hx2]) hH)
  have hr4 := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ (X : ℝ)^4 by positivity)
  have hb' := mul_le_mul_of_nonneg_left (hb ht) (Nat.cast_nonneg (α := ℝ) X)
  unfold deficitCap
  linarith only [deficit_sq_le X, hb', hr4]

theorem rh_of_deficit (h : DeficitTest) (cx : CX_RH_TPC_MIXED_SIEVE)
    (ht : AttackOnTPC.TwinPrimeConjecture) : _root_.RiemannHypothesis := by
  by_contra hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h hf).and (deficit_at_twin cx))
  obtain ⟨p, hp, hpair⟩ := ht N
  exact (hN p hp).1.not_ge ((hN p hp).2 hpair)

end AttackOnTPC.RHTPC
