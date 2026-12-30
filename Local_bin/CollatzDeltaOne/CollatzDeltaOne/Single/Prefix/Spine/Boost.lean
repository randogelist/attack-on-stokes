import CollatzDeltaOne.Single.Prefix.Spine.Basic

/-! An odd inverse step multiplies a class bound by 3/2. For the new
class choose the forward image of an odd representative of the old one.
This operation is on full node weights, after removing the path restriction. -/
namespace CollatzDeltaOne.Single.Prefix
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem odd_representative (d a : ℕ) :
    ∃ z : ℕ, z % 2 = 1 ∧ z ≡ a [MOD 3^d] := by
  by_cases ha : a % 2 = 1
  · exact ⟨a,ha,Nat.ModEq.refl _⟩
  have hp : (3:ℕ)^d % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  refine ⟨a+3^d,by omega,?_⟩
  change (a+3^d) % (3^d) = a % (3^d)
  exact Nat.add_mod_right _ _

private theorem lift_residue (d a : ℕ) :
    ∃ b : ℕ, ∀ y : ℕ, 0 < y → y ≡ b [MOD 3^(d+1)] →
      y % 3 = 2 ∧ 0 < (2*y-1)/3 ∧ (2*y-1)/3 ≡ a [MOD 3^d] := by
  obtain ⟨z,hz,hza⟩ := odd_representative d a
  let b := (3*z+1)/2
  have hb : 2*b = 3*z+1 := by dsimp [b]; omega
  refine ⟨b,?_⟩
  intro y hy hr
  rw [pow_succ' (3:ℕ) d] at hr
  have h3 : y ≡ b [MOD 3] := Nat.ModEq.of_dvd (dvd_mul_right 3 (3^d)) hr
  change y % 3 = b % 3 at h3
  have hy3 : y % 3 = 2 := by omega
  refine ⟨hy3,by omega,?_⟩
  have he : 2*y = 3*((2*y-1)/3)+1 := by omega
  have h2 : 2*y ≡ 2*b [MOD 3 * 3^d] := hr.mul_left 2
  rw [he,hb] at h2
  have hc : 3*((2*y-1)/3) ≡ 3*z [MOD 3 * 3^d] :=
    Nat.ModEq.add_right_cancel' 1 h2
  have hw : (2*y-1)/3 ≡ z [MOD 3^d] :=
    Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0) hc
  exact hw.trans hza

private theorem odd_step (t y : ℕ) (hy : 0 < y) (hr : y % 3 = 2) :
    3/2 * Inverse.atNode t ((2*y-1)/3) ≤ Inverse.atNode (t+1) y := by
  have hn := node_nonneg t (2*y)
  simp only [node_eq, Spine.Paths.W] at hn ⊢
  rw [Nat.add_comm t 1, Spine.Paths.op_add 1 t, Spine.Paths.op_one _ hy, if_pos hr]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hn) (by norm_num)

theorem ClassBound.boost {c : ℝ} (h : ClassBound c) : ClassBound (3/2*c) := by
  obtain ⟨d,a,N,hN⟩ := h
  obtain ⟨b,hb⟩ := lift_residue d a
  refine ⟨d+1,b,N+1,?_⟩
  intro y hy hr t ht
  obtain ⟨hy3,hw,ha⟩ := hb y hy hr
  cases t with
  | zero => omega
  | succ t =>
    exact (mul_le_mul_of_nonneg_left (hN _ hw ha t (Nat.le_of_succ_le_succ ht))
      (by norm_num : (0:ℝ) ≤ 3/2)).trans (odd_step t y hy hy3)

theorem ClassBound.iterate {c : ℝ} (h : ClassBound c) (k : ℕ) :
    ClassBound ((3/2)^k*c) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ih.boost

theorem half_of_fourteenth (h : ClassBound (1/14)) : ClassBound (1/2) :=
  (h.iterate 5).weaken (by norm_num)

end CollatzDeltaOne.Single.Prefix
