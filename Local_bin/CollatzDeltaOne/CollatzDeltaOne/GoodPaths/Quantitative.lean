import CollatzDeltaOne.GoodPaths.Bounded
import CollatzDeltaOne.GoodPaths.main

/-! The quantitative question is how early a favorable cylinder appears.
Only the implication at a specified rank uses a hypothesis. -/
namespace CollatzDeltaOne.GoodPaths
open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem floor_at_rank {t : ℕ} (h : Cell t) :
    ∃ δ : ℝ, 1 / (56 * drift * (4:ℝ)^(3^t:ℕ)) ≤ δ ∧ δ ≤ 1 ∧
      Tendsto share atTop (𝓝 δ) := by
  obtain ⟨A,hA,_,hu,ht⟩ := density_limit
  refine ⟨A / drift, ?_, hu, ht⟩
  have hh : 1 / (14 * (4:ℝ)^(3^t:ℕ)) ≤ 4*A := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (hA.const_mul 4) ?_
    filter_upwards [bounded_weight h] with n hn
    exact hn.trans (Inverse.weight_le n)
  have hd := drift_pos
  rw [div_le_div_iff₀ (by positivity) hd]
  rw [div_le_iff₀ (by positivity)] at hh
  nlinarith only [mul_le_mul_of_nonneg_right hh hd.le]

theorem some_rank :
    ∃ t : ℕ, ∃ δ : ℝ, 1 / (56 * drift * (4:ℝ)^(3^t:ℕ)) ≤ δ ∧ δ ≤ 1 ∧
      Tendsto share atTop (𝓝 δ) := by
  obtain ⟨t, h⟩ := common_cell
  exact ⟨t, floor_at_rank h⟩

private theorem linpow (l : ℕ) : 2 * (l:ℝ) ≤ (2:ℝ)^l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [Nat.cast_succ,pow_succ]
    by_cases h : l = 0
    · subst l; norm_num
    have hl : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    linarith

private theorem reserve_bound (q l m : ℕ) (hq : 3 ≤ q) (hl : 1 ≤ l) (hm : m ≤ l) :
    (99/1000:ℝ) * ((2*(l:ℝ))^q / 4^(q*l)) ≤ 1 / (14*4^m) := by
  have h1 : (2*(l:ℝ))^q ≤ (2:ℝ)^(q*l) := by
    rw [Nat.mul_comm q l,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (linpow l) q
  have h2 : (2:ℝ) * (2:ℝ)^(q*l) * 4^m ≤ (4:ℝ)^(q*l) := by
    have h3 := Nat.mul_le_mul_right l hq
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul,
        ← pow_succ', ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (4:ℝ)^m)
  nlinarith only [h2,he,show (0:ℝ) ≤ (2:ℝ)^(q*l) * 4^m by positivity]

/-- A sufficient early-onset condition for the prescribed r7 number. -/
theorem r7_of_early {t : ℕ} (ht : t ≤ 2^34) (h : Cell t) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  have hq : 3 ≤ Q := by unfold Q; norm_num
  have hl : 1 ≤ L := by
    unfold L
    exact Nat.pow_pos (by decide : 0 < (3:ℕ))
  have hm : 3^t ≤ L := Nat.pow_le_pow_right (by decide) ht
  have hk : kappa ≤ 1 / (14 * (4:ℝ)^(3^t:ℕ)) := reserve_bound Q L _ hq hl hm
  refine of_shell_and_weight shell_mix ?_
  intro ε he
  apply Eventually.frequently
  filter_upwards [bounded_weight h] with n hn
  exact (sub_le_self kappa he.le).trans (hk.trans hn)

#print axioms CollatzDeltaOne.GoodPaths.some_rank
#print axioms CollatzDeltaOne.GoodPaths.r7_of_early

end
end CollatzDeltaOne.GoodPaths
