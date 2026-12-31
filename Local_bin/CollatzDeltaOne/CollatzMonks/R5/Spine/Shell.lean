import CollatzMonks.Spine.Progression

namespace CollatzMonks.R5

lemma drift_witness (m : ℕ) : ∃ t : ℕ, 3^t * 2^(3*m) ≤ 4^t := by
  refine ⟨8*m, ?_⟩
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) m

lemma margin_witness (m : ℕ) : ∃ r : ℕ, m^2 ≤ r^3 := by
  refine ⟨m, ?_⟩
  cases m with
  | zero => norm_num
  | succ n =>
    calc
      (n+1)^2 = (n+1)^2 * 1 := by ring
      _ ≤ (n+1)^2 * (n+1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n+1)^3 := by ring

noncomputable def clock (m : ℕ) : ℕ :=
  Nat.find (drift_witness m) + Nat.find (margin_witness m)

-- m ≥ 2 gives the interval [2^(m-2),2^m) of progression indices.
def q (m : ℕ) : ℕ := 2^(m-2)
def J (m T : ℕ) : ℕ := B T (4*q m) - B T (q m)

noncomputable def frac (m T : ℕ) : ℝ :=
  (J m T : ℝ) / (3*(q m : ℝ))

def CX_0 : Prop :=
  Filter.Tendsto (fun m => frac m (clock m)) Filter.atTop (nhds 0)

open scoped Classical

lemma next_A (n : ℕ) : A (n+1) = A n + (if Hit (n+1) then 1 else 0) := by
  classical
  unfold A
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp

lemma twice (n : ℕ) :
    A (2*(n+1)) = A (2*n) + (if Hit (2*n+1) then 1 else 0) +
      (if Hit (n+1) then 1 else 0) := by
  have he : Hit (2*n+1+1) ↔ Hit (n+1) := by
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    exact ⟨strip, fun h => back (by rw [even_step]; exact h)⟩
  rw [show 2*(n+1) = 2*n+1+1 by omega, next_A (2*n+1), next_A (2*n), he]

lemma odd_or_missed (T i : ℕ) : Hit (2*i+1) ∨ missed T i = true := by
  by_cases h : Hit (2*i+1)
  · exact Or.inl h
  right
  have hn : ¬ Hit (P i) := by
    intro hp
    apply h
    apply back
    rw [show C (2*i+1) = 2*P i by unfold C P; split <;> omega]
    apply back
    rw [even_step]
    exact hp
  unfold missed
  cases he : (List.range (T+1)).any (fun t => decide (C^[t] (P i) = 1)) with
  | false => rfl
  | true =>
    obtain ⟨t, _, ht⟩ := List.any_eq_true.mp he
    exact (hn ⟨t,of_decide_eq_true ht⟩).elim

lemma shell_count (T a b : ℕ) (hab : a ≤ b) :
    b + A (2*a) + A b + B T a ≤
    a + A a + A (2*b) + B T b := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b _ ih =>
    rw [twice b, next_A b]
    simp only [B]
    rcases odd_or_missed T b with h|h
    · rw [if_pos h]
      omega
    · simp only [h, if_true]
      omega

lemma shell_bound (m T : ℕ) :
    3*q m + A (2*q m) + A (4*q m) ≤
      A (q m) + A (8*q m) + J m T := by
  have h := shell_count T (q m) (4*q m) (by omega)
  rw [show 2*(4*q m) = 8*q m by omega] at h
  unfold J
  omega

end CollatzMonks.R5
