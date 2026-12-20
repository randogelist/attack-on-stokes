import AttackOnTPC.RHTPC.Spine.Definitions

/-!
# Existence and minimality of the predictor

The reciprocal increment at m is at least 1/m. Each block (n,2n]
therefore contributes at least one half to C.
-/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC

private theorem pred_split (f : ℕ → ℝ) {l m n : ℕ} (hl : l ≤ m) (hm : m ≤ n) :
    ∑ i ∈ Finset.Icc l n, f i =
      (∑ i ∈ Finset.Icc l m, f i) + ∑ i ∈ Finset.Ioc m n, f i := by
  have he : Finset.Icc l n = Finset.Icc l m ∪ Finset.Ioc m n := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc l m) (Finset.Ioc m n) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact ((Finset.mem_Ioc.mp hj).1).not_ge (Finset.mem_Icc.mp hi).2
  rw [he, Finset.sum_union hd]

theorem pred_h_bounds {m : ℕ} (hm : 2 ≤ m) : 0 < h m ∧ h m ≤ (m : ℝ) := by
  have h1 : 1 ≤ m := by omega
  have h2 : m < m^2 := by nlinarith
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr h1
  unfold h H
  rw [pred_split (fun i : ℕ => (i : ℝ)⁻¹) h1 h2.le, add_sub_cancel_left]
  constructor
  · refine Finset.sum_pos ?_ ⟨m^2, Finset.mem_Ioc.mpr ⟨h2, le_rfl⟩⟩
    intro i hi
    have him : m < i := (Finset.mem_Ioc.mp hi).1
    exact inv_pos.mpr (hp.trans (Nat.cast_lt.mpr him))
  · calc
      _ ≤ ∑ _i ∈ Finset.Ioc m (m^2), (m : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact inv_anti₀ hp (Nat.cast_le.mpr (Finset.mem_Ioc.mp hi).1.le)
      _ = ((m^2 - m : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      _ ≤ ((m^2 : ℕ) : ℝ) * (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (inv_nonneg.mpr hp.le)
      _ = m := by rw [Nat.cast_pow, sq, mul_inv_cancel_right₀ hp.ne']

private theorem pred_double {n : ℕ} (hn : 2 ≤ n) : C n + 1 / 2 ≤ C (2*n) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold C
  rw [pred_split (fun i : ℕ => (h i)⁻¹) hn (show n ≤ 2*n by omega)]
  refine add_le_add le_rfl ?_
  calc
    (1 : ℝ) / 2 = ∑ _i ∈ Finset.Ioc n (2*n), ((2*n : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*n-n = n by omega,
        Nat.cast_mul, Nat.cast_two, ← div_eq_mul_inv]
      exact (div_eq_div_iff (by norm_num) (by positivity)).mpr (by ring)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hni, hi2⟩ := Finset.mem_Ioc.mp hi
      obtain ⟨hpos, hle⟩ := pred_h_bounds (hn.trans hni.le)
      exact inv_anti₀ hpos (hle.trans (Nat.cast_le.mpr hi2))

theorem predictor_exists (k : ℕ) : ∃ n : ℕ, 2 ≤ n ∧ (k : ℝ) ≤ C n := by
  induction k with
  | zero =>
    refine ⟨2, le_rfl, ?_⟩
    rw [Nat.cast_zero]
    unfold C
    exact Finset.sum_nonneg fun i hi =>
      (inv_pos.mpr (pred_h_bounds (Finset.mem_Icc.mp hi).1).1).le
  | succ k ih =>
    obtain ⟨n, hn, hk⟩ := ih
    have hn' : 2 ≤ 2*n := by omega
    refine ⟨2*(2*n), by omega, ?_⟩
    rw [Nat.cast_succ]
    linarith only [hk, pred_double hn, pred_double hn']

theorem a_spec (k : ℕ) : 2 ≤ a k ∧ (k : ℝ) ≤ C (a k) := by
  let S := {n : ℕ | 2 ≤ n ∧ (k : ℝ) ≤ C n}
  have hS : S.Nonempty := predictor_exists k
  exact Nat.sInf_mem hS

theorem a_min {k n : ℕ} (hn : 2 ≤ n) (hk : (k : ℝ) ≤ C n) : a k ≤ n := by
  unfold a
  exact Nat.sInf_le ⟨hn, hk⟩

end AttackOnTPC.RHTPC
