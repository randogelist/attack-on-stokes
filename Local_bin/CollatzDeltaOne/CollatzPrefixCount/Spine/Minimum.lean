import CollatzReciprocalSummability20Bridge

set_option autoImplicit false
noncomputable section

namespace ConditionalClosure.Reciprocal20

open CollatzAP

/-- At the binary length of y, the integer potential has not decreased. -/
def slow (K y : ℕ) : Prop :=
  let j := Nat.log 2 y
  y ^ K ≤ 2 ^ j * (orbit j y) ^ K

/-- Minimize the attained potential values over the whole orbit.
The value at time zero bounds the time at which this minimum is attained. -/
theorem slow_record {K Y X T n : ℕ} (hK : 0 < K) (hn : OrbitTail Y n)
    (hnX : n ≤ X) (hT : X ^ K < 2 ^ (T + 1)) :
    ∃ t ≤ T, slow K (orbit t n) ∧ ∀ i ≤ t, orbit t n ≤ orbit i n := by
  classical
  let F : ℕ → ℕ := fun i => 2 ^ i * (orbit i n) ^ K
  have hex : ∃ v : ℕ, ∃ i : ℕ, F i = v := ⟨F 0, 0, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  have least (i : ℕ) : F t ≤ F i := by
    rw [ht]
    exact Nat.find_min' hex ⟨i, rfl⟩
  have hy : 0 < orbit t n := lt_of_le_of_lt (Nat.zero_le Y) (hn.2 t)
  have htT : t ≤ T := by
    have low : 2 ^ t ≤ F t := by
      have hp : 1 ≤ (orbit t n) ^ K := one_le_pow₀ (show 1 ≤ orbit t n from hy)
      simpa only [F, mul_one] using Nat.mul_le_mul_left (2 ^ t) hp
    have high : 2 ^ t < 2 ^ (T + 1) := by
      calc
        2 ^ t ≤ F t := low
        _ ≤ F 0 := least 0
        _ = n ^ K := by simp only [F, pow_zero, one_mul, show orbit 0 n = n from rfl]
        _ ≤ X ^ K := pow_le_pow_left₀ (Nat.zero_le _) hnX K
        _ < 2 ^ (T + 1) := hT
    by_contra ht'
    exact (not_le_of_gt high) (pow_le_pow_right₀ (by norm_num) (by omega))
  refine ⟨t, htT, ?_, ?_⟩
  · let j := Nat.log 2 (orbit t n)
    have h := least (t + j)
    dsimp only [F] at h
    rw [pow_add, Nat.add_comm t j, orbit_add, Nat.mul_assoc] at h
    change (orbit t n) ^ K ≤ 2 ^ j * (orbit j (orbit t n)) ^ K
    exact le_of_mul_le_mul_left h (by positivity)
  · intro i hi
    by_contra! hlt
    have hp : (orbit i n) ^ K < (orbit t n) ^ K := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      rw [hk, pow_succ, pow_succ]
      calc
        (orbit i n) ^ k * orbit i n ≤ (orbit t n) ^ k * orbit i n :=
          Nat.mul_le_mul_right _ (pow_le_pow_left₀ (Nat.zero_le _) hlt.le k)
        _ < (orbit t n) ^ k * orbit t n := mul_lt_mul_of_pos_left hlt (pow_pos hy k)
    have hfi : F i < F t := by
      calc
        F i ≤ 2 ^ t * (orbit i n) ^ K :=
          Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hi)
        _ < F t := mul_lt_mul_of_pos_left hp (by positivity : 0 < (2 : ℕ) ^ t)
    exact (not_lt_of_ge (least i)) hfi

end ConditionalClosure.Reciprocal20
end
