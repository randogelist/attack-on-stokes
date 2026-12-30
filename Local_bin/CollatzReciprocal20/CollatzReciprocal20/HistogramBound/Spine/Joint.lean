import CollatzReciprocal20.Spine.BXM28
import CollatzUniformPrefixBound.Spine.Parity
import CollatzUniformPrefixBound.Spine.Primitive

/-! The two histograms use opposite recursions for counting odd steps.
Identify their entries before applying the arbitrary-power joint estimate.
This argument uses all lengths, not just the dyadic subsequence. -/
namespace CollatzRS20
open CollatzAP CollatzUniformPrefixBound
open ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem record_last (t n : ℕ) :
    recordOdds (t+1) n = recordOdds t n + orbit t n % 2 := by
  induction t generalizing n with
  | zero =>
    simp only [recordOdds, orbit_zero]
    split <;> omega
  | succ t ih =>
    change recordOdds (t+1) (H n) + (if n % 2 = 0 then 0 else 1) =
      recordOdds t (H n) + (if n % 2 = 0 then 0 else 1) + orbit (t+1) n % 2
    rw [ih (H n), orbit_succ_first t n]
    omega

theorem oddCount_eq_record (t n : ℕ) : oddCount t n = recordOdds t n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [oddCount, ih, record_last]

private theorem entry_eq_record : entry = Periods.entry := by
  funext t i
  simp only [entry, Periods.entry, tag, Periods.tag, oddCount_eq_record, stride, Periods.stride]

theorem discrepancy_eq_record (t : ℕ) : discrepancy t = Periods.discrepancy t := by
  unfold discrepancy supportAt CollatzRS20.excess restrictedCount fullCount
  rw [entry_eq_record] <;> rfl

/-- BXM (28), at any prescribed natural exponent, in the original
numerator coordinates and with the original factor 3 in the bound. -/
theorem bxm28_all (m : ℕ) : BXM28 m := by
  obtain ⟨L,_,hL⟩ := joint_of_primitive m (primitive_decay (m+3))
  obtain ⟨K,hK⟩ := exists_nat_ge L
  refine ⟨K, 1, ?_⟩
  intro t ht
  have hr : (t : ℝ)^m * (Periods.discrepancy t : ℝ) ≤ (K : ℝ) * (2 : ℝ)^t :=
    calc
      _ ≤ (t : ℝ)^m * err t :=
        mul_le_mul_of_nonneg_left (discrepancy_le_err t) (by positivity)
      _ ≤ L * (2 : ℝ)^t := hL t ht
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  have hn : t^m * discrepancy t ≤ K * 2^t := by
    rw [discrepancy_eq_record]
    exact_mod_cast hr
  calc
    t^m * offsetVariation t = 2 * (t^m * discrepancy t) := by
      rw [offsetVariation_eq, mul_left_comm]
    _ ≤ 2 * (K * 2^t) := Nat.mul_le_mul_left _ hn
    _ ≤ 3 * (K * 2^t) := Nat.mul_le_mul_right _ (by decide)
    _ = K * (3 * 2^t) := mul_left_comm _ _ _

end CollatzRS20
