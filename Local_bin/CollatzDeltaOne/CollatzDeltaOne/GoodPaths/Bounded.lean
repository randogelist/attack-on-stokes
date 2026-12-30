import CollatzDeltaOne.GoodPaths.Steer

/-! A bounded pivot for the steering step. A favorable cylinder of
rank t has a representative in the inverse tree at depth ≤ 2*3^t. -/
namespace CollatzDeltaOne.GoodPaths
open CollatzAP Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem pivot_add (i j x : ℕ) :
    pivot (i+j) x = pivot i (pivot j x) := by
  induction i with
  | zero => simp [pivot]
  | succ i ih => rw [Nat.succ_add,pivot,ih,pivot]

theorem bounded_residue (t a : ℕ) :
    ∃ k < 3^t, pivot k 5 % 3^t = a % 3^t := by
  induction t with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ t ih =>
    obtain ⟨k,hk,hr⟩ := ih
    let m := 3^t
    have hj (x : ℕ) : pivot m x % (3*m) = (x+m) % (3*m) :=
      pivot_ternary_jump t x
    rw [pow_succ']
    change ∃ j < 3*m, pivot j 5 % (3*m) = a % (3*m)
    change k < m at hk
    rcases ternary_residue_cover m a (pivot k 5) (by omega) hr with h|h|h
    · exact ⟨k,by omega,h⟩
    · refine ⟨m+k,by omega,?_⟩
      rw [pivot_add,hj,h]
    · refine ⟨m+(m+k),by omega,?_⟩
      rw [pivot_add,pivot_add,hj,← Nat.mod_add_mod,hj,Nat.mod_add_mod,
        show pivot k 5 + m + m = pivot k 5 + 2*m by omega,h]

theorem pivot_layer (k : ℕ) : pivot k 5 ∈ Inverse.layer (2*k+2) := by
  rw [Inverse.mem_layer_iff]
  induction k with
  | zero => decide
  | succ k ih =>
    let n := pivot k 5
    have hn : n % 2 = 1 := pivot_odd k 5 (by decide)
    have h1 : H (4*n+1) = 6*n+2 := by unfold H; split <;> omega
    have h2 : H (6*n+2) = 3*n+1 := by unfold H; split <;> omega
    have h3 : H (3*n+1) = H n := by unfold H; split <;> split <;> omega
    rw [show 2*(k+1)+2 = (2*k+1)+1+1+1 by omega, pivot,
      orbit_succ_first, h1, orbit_succ_first, h2, orbit_succ_first,h3]
    rw [show 2*k+2 = (2*k+1)+1 by omega,orbit_succ_first] at ih
    exact ih

def Cell (t : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ y : ℕ, 0 < y → y % (3^t) = a % (3^t) →
    ∀ u : ℕ, t ≤ u → 1/14 ≤ D u y

theorem bounded_weight {t : ℕ} (h : Cell t) :
    ∀ᶠ u in atTop, 1 / (14 * (4:ℝ)^(3^t:ℕ)) ≤ Inverse.weight u := by
  obtain ⟨a,_,hc⟩ := h
  obtain ⟨k,hk,hr⟩ := bounded_residue t a
  let s := 2*k+2
  let y := pivot k 5
  have hy : y ∈ Inverse.layer s := pivot_layer k
  have hp : (2:ℝ)^s ≤ 4^(3^t:ℕ) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [s]; omega)
  filter_upwards [eventually_ge_atTop (s+t)] with u hu
  let v := u-s
  have hd : 1/14 ≤ W v y :=
    (hc y (Inverse.layer_positive hy) hr v (by dsimp [v]; omega)).trans (K_le v y)
  have he : s+v = u := by dsimp [v]; omega
  rw [← he, Inverse.cut]
  have hw (n : ℕ) : Inverse.atNode v n = W v n := by
    simp only [Inverse.atNode,W,op,fiber,mul_one]
  have hf : 1 / (4:ℝ)^(3^t:ℕ) ≤ Inverse.factor s y := by
    unfold Inverse.factor
    refine le_trans (one_div_le_one_div_of_le (by positivity) hp) ?_
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  calc
    _ = (1 / (4:ℝ)^(3^t:ℕ)) * (1/14) := by rw [div_mul_div_comm]; ring
    _ ≤ Inverse.factor s y * Inverse.atNode v y := by
      rw [hw]
      exact mul_le_mul hf hd (by norm_num) (Inverse.factor_nonneg _ _)
    _ ≤ _ := by
      refine Finset.single_le_sum (f := fun n => Inverse.factor s n * Inverse.atNode v n)
        (fun n _ => mul_nonneg (Inverse.factor_nonneg s n) ?_) hy
      rw [hw]
      exact op_nonneg v (f := fun _ => 1) (fun _ _ => zero_le_one) n

end
end CollatzDeltaOne.GoodPaths
