import CX_CUT_UNCONDITIONAL.Spine.RegistryRange
import CX_CUT_UNCONDITIONAL.Spine.Window

/-! Distinct divisors at or above 724 have distinct cofactors in [1,41]. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment Finset

private theorem cofactor_bounds (m j : ℕ) (lo : 1 ≤ m) (hi : m ≤ 29869)
    (hj : 724 ≤ j) (hd : j ∣ m) :
    1 ≤ m / j ∧ m / j ≤ 41 ∧ 724 * (m / j) ≤ m := by
  have e := Nat.div_mul_cancel hd
  have lower : 1 ≤ m / j := by
    change 0 < m / j
    apply Nat.pos_of_ne_zero
    intro z
    rw [z, zero_mul] at e
    exact (Nat.ne_of_gt (show 0 < m from lo)) e.symm
  have small : 724 * (m / j) ≤ m := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hj).trans_eq e
  exact ⟨lower, by omega, small⟩

private theorem divisor_count (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 29869) :
    ((range m).filter fun i => 724 ≤ i+1 ∧ i+1 ∣ m).card ≤ 41 := by
  let I := (range m).filter fun i => 724 ≤ i+1 ∧ i+1 ∣ m
  have h : I.card ≤ (Icc 1 (41 : ℕ)).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => m / (i+1))
    · intro i hi'
      obtain ⟨hj,hd⟩ := (Finset.mem_filter.mp hi').2
      obtain ⟨a,b,_⟩ := cofactor_bounds m (i+1) lo hi hj hd
      exact Finset.mem_Icc.mpr ⟨a,b⟩
    · intro i hi' j hj' he
      change m / (i+1) = m / (j+1) at he
      obtain ⟨large,di⟩ := (Finset.mem_filter.mp hi').2
      have dj := (Finset.mem_filter.mp hj').2.2
      have pos : 0 < m / (i+1) := (cofactor_bounds m (i+1) lo hi large di).1
      have eq : m / (i+1) * (i+1) = m / (i+1) * (j+1) := by
        rw [Nat.div_mul_cancel di, he, Nat.div_mul_cancel dj]
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left pos eq)
  exact h.trans (by rw [Nat.card_Icc])

private theorem scalar_window (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 41) :
    44000 * 49^k < (724*k)^3 * 30^k := by
  interval_cases k <;> decide

private theorem scaled_window (m k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 41) (hle : 724*k ≤ m) :
    44000 * (49/30 : ℝ)^k ≤ (m : ℝ)^3 := by
  have h : 44000 * 49^k < m^3 * 30^k :=
    (scalar_window k lo hi).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 3))
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast h.le

private theorem registry_term_bound (S T : Registry) (m i : ℕ) (lo : 1 ≤ m) (hi : m ≤ 29869) :
    |term (cut (UniversalRows S)) m i - term (cut (UniversalRows T)) m i| ≤
      if 724 ≤ i+1 ∧ i+1 ∣ m then (m : ℝ)^3 else 0 := by
  by_cases hd : i+1 ∣ m
  · simp only [term, if_pos hd]
    by_cases hj : i+1 < 724 ∨ (i+1) % 2 = 1
    · have eq : cut (UniversalRows S) (i+1) = cut (UniversalRows T) (i+1) := by
        change oneCut (UniversalRows S (i+1)) = oneCut (UniversalRows T (i+1))
        rw [universal_slot_eq724 S T _ hj]
      rw [eq, sub_self, abs_zero]
      split_ifs <;> positivity
    · have large : 724 ≤ i+1 := by omega
      have even : ¬ (i+1) % 2 = 1 := by omega
      rw [if_pos (And.intro large hd)]
      obtain ⟨a,b,c⟩ := cofactor_bounds m (i+1) lo hi large hd
      have localRow (U : Registry) :
          |moment (cut (UniversalRows U) (i+1)) (m / (i+1)) /
              ((cut (UniversalRows U) (i+1)).cost : ℝ)| ≤
            22000 * (49/30 : ℝ)^(m / (i+1)) := by
        change |moment (oneCut (UniversalRows U (i+1))) (m / (i+1)) /
          ((UniversalRows U (i+1)).cost : ℝ)| ≤ _
        simp only [UniversalRows, joined, if_neg even]
        exact picked_window U _ _ b
      apply (cut_abs_sub _ _).trans
      apply (add_le_add (localRow S) (localRow T)).trans
      linarith only [scaled_window m _ a b c]
  · simp [term, hd]

theorem registry_difference_41 (S T : Registry) (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 29869) :
    |total (cut (UniversalRows S)) m - total (cut (UniversalRows T)) m| ≤
      41 * (m : ℝ)^3 := by
  unfold total
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => registry_term_bound S T m i lo hi)).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((range m).filter fun i => 724 ≤ i+1 ∧ i+1 ∣ m).card : ℝ) ≤ 41 := by
    exact_mod_cast divisor_count m lo hi
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end CutConstruction
end
