import CX_CUT_UNCONDITIONAL.Spine.Sparse

/-! A sufficient E06 estimate on the selected rows, only through order 41.
No assertion about a sum of divisors is included in Local41. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment Finset

def Local41 : Prop :=
  ∀ (S : Registry) (j : ℕ), j ∈ possibleSlots →
    ∀ k : ℕ, 1 ≤ k → k ≤ 41 →
      |moment (cut (UniversalRows S) j) k /
        ((cut (UniversalRows S) j).cost : ℝ)| ≤ 394 * (5/3 : ℝ)^k

set_option maxHeartbeats 800000 in
private theorem scalar41 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 41) :
    16*788*5^k < (724*k)^3*3^k := by
  interval_cases k <;> decide

private theorem scale41 (m j : ℕ) (lo : 1 ≤ m) (hi : m ≤ 29869)
    (hj : j ∈ possibleSlots) (hd : j ∣ m) :
    1 ≤ m / j ∧ m / j ≤ 41 ∧ 788 * (5/3 : ℝ)^(m / j) ≤ (m : ℝ)^3 / 16 := by
  have large : 724 ≤ j := by
    simp [possibleSlots] at hj
    omega
  have e := Nat.div_mul_cancel hd
  have lower : 1 ≤ m / j := by
    by_contra! h
    have z : m / j = 0 := by omega
    rw [z, zero_mul] at e
    omega
  have small : 724 * (m / j) ≤ m := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ large).trans_eq e
  have upper : m / j ≤ 41 := by omega
  refine ⟨lower, upper, ?_⟩
  have n : 16*788*5^(m/j) < m^3 * 3^(m/j) :=
    (scalar41 _ lower upper).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 3))
  have r : (16:ℝ)*788*5^(m/j) < (m:ℝ)^3 * 3^(m/j) := by exact_mod_cast n
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith only [r]

private theorem sub_abs_bound (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  obtain ⟨lx,ux⟩ := abs_le.mp (le_refl |x|)
  obtain ⟨ly,uy⟩ := abs_le.mp (le_refl |y|)
  exact abs_le.mpr ⟨by linarith only [lx,uy], by linarith only [ux,ly]⟩

private theorem slots_card (m : ℕ) :
    ((range m).filter fun i => i+1 ∈ possibleSlots).card ≤ 16 := by
  let I := (range m).filter fun i => i+1 ∈ possibleSlots
  have h : I.card ≤ possibleSlots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => i+1)
    · intro i hi
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ he
      exact Nat.add_right_cancel he
  exact h.trans (by decide)

theorem registry_difference_of_local41 (h : Local41) :
    RegistryDifferenceTarget := by
  intro S T m lo hi
  let d := fun i => term (cut (UniversalRows S)) m i - term (cut (UniversalRows T)) m i
  have pt (i : ℕ) (hmem : i ∈ range m) :
      |d i| ≤ if i+1 ∈ possibleSlots then (m:ℝ)^3 / 16 else 0 := by
    have lt := Finset.mem_range.mp hmem
    by_cases hj : i+1 ∈ possibleSlots
    · rw [if_pos hj]
      by_cases hd : i+1 ∣ m
      · obtain ⟨l,u,b⟩ := scale41 m _ lo hi hj hd
        simp only [d, term, if_pos hd]
        apply (sub_abs_bound _ _).trans
        apply le_trans (add_le_add (h S _ hj _ l u) (h T _ hj _ l u))
        linarith only [b]
      · simp [d, term, hd] <;> positivity
    · have eq : cut (UniversalRows S) (i+1) = cut (UniversalRows T) (i+1) := by
        change oneCut (UniversalRows S (i+1)) = oneCut (UniversalRows T (i+1))
        rw [universal_same_unlisted S T (i+1) (by omega) (by omega) hj]
      simp only [d, term, eq, sub_self, abs_zero, if_neg hj, le_refl]
  have sum : |∑ i ∈ range m, d i| ≤ (m:ℝ)^3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum pt).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have boundN := slots_card m
    have boundR : (((range m).filter fun i => i+1 ∈ possibleSlots).card : ℝ) ≤ 16 :=
      by exact_mod_cast boundN
    exact (mul_le_mul_of_nonneg_right boundR (by positivity : 0 ≤ (m:ℝ)^3 / 16)).trans
      (le_of_eq (by ring))
  change |(∑ i ∈ range m, term (cut (UniversalRows S)) m i) -
          (∑ i ∈ range m, term (cut (UniversalRows T)) m i)| < _
  rw [← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt sum
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr lo
  have hp : 0 < (m:ℝ)^3 := by positivity
  split_ifs <;> linarith only [hp]

end CutConstruction
end
