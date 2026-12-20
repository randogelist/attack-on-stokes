import AttackOnTPC.RHTPC.Spine.DeficitGrowth
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Exponential

/-!
# Normalized logarithmic moments of the integer discrepancy

The shifted frequency is fixed before the logarithmic order is chosen.
The analytic condition compares a shifted coefficient with the real
coefficient. It does not mention a deficit, test cutoff or sieve.
-/
set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def logPacket (b : ℝ) (m n : ℕ) : ℝ :=
  ((b * Real.log n)^m / (m.factorial : ℝ)) / (n : ℝ)^b

def packetGap (b τ : ℝ) (m Y : ℕ) : ℝ :=
  ‖∑ n ∈ Finset.Icc 2 Y, ((U n * logPacket b m n : ℝ) : ℂ) *
    (n : ℂ)^(-(τ : ℂ) * Complex.I)‖ -
    ∑ n ∈ Finset.Icc 2 Y, U n * logPacket b m n

/-- At each large order k some coefficient up to order k separates the
two frequencies. Y can be arbitrarily large for this fixed coefficient. -/
def MellinPacketGap : Prop :=
  ¬ _root_.RiemannHypothesis →
    ∃ (t : ℕ) (u c A τ : ℝ), 0 < t ∧ 0 < u ∧ 0 < c ∧ 0 < A ∧
      5 / 2 < c * Real.log A ∧ c * Real.log (((u + t + 4) / u) / A) < t ∧
      ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, m ≤ k ∧
        ∃ᶠ Y : ℕ in atTop, A^k ≤ packetGap (u + t + 4) τ m Y

theorem logPacket_bounds {b : ℝ} (hb : 0 < b) (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ logPacket b m n ∧ logPacket b m n ≤ 1 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := zero_lt_one.trans_le hn'
  have hl := Real.log_nonneg hn'
  unfold logPacket
  refine ⟨by positivity, (div_le_one (Real.rpow_pos_of_pos hp _)).2 ?_⟩
  rw [Real.rpow_def_of_pos hp, mul_comm (Real.log n) b]
  exact Real.pow_div_factorial_le_exp (mul_nonneg hb.le hl) m

private theorem packet_zero_phase (τ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ‖(n : ℂ)^(-(τ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
  simp

private theorem packet_cost (b : ℝ) (m n : ℕ) (h : 0 ≤ logPacket b m n) :
    |U n * logPacket b m n| - U n * logPacket b m n =
      2 * (max 0 (-U n) * logPacket b m n) := by
  rw [abs_mul, abs_of_nonneg h]
  rcases le_total 0 (U n) with hu|hu
  · rw [abs_of_nonneg hu, max_eq_left (neg_nonpos.mpr hu)]
    ring
  · rw [abs_of_nonpos hu, max_eq_right (neg_nonneg.mpr hu)]
    ring

theorem packetGap_le {b : ℝ} (hb : 0 < b) (τ : ℝ) (m Y : ℕ) :
    packetGap b τ m Y ≤
      2 * ∑ n ∈ Finset.Icc 2 Y, max 0 (-U n) * logPacket b m n := by
  unfold packetGap
  refine (sub_le_sub (norm_sum_le _ _) le_rfl).trans ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have h2 := (Finset.mem_Icc.mp hn).1
  rw [norm_mul, packet_zero_phase τ h2, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (packet_cost b m n (logPacket_bounds hb m h2).1).le

/-- Only the negative side of U needs growth control. -/
theorem negative_U_le (n : ℕ) : max 0 (-U n) ≤ (n : ℝ)^2 := by
  refine max_le (sq_nonneg _) ?_
  rw [U, ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 2 n, (n : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hc : primeCount m ≤ n := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        have := (Finset.mem_Icc.mp hm).2
        omega
      linarith only [(Nat.cast_le.mpr hc : (primeCount m : ℝ) ≤ n),
        Nat.cast_nonneg (α := ℝ) ⌊C m⌋₊]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

end AttackOnTPC.RHTPC
