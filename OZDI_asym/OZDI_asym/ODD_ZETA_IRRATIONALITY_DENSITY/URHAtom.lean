import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProfile

/-! Uniform control of the largest probability at a single integer site. -/

noncomputable section

namespace Secondgen.Admission.OddURH

private theorem atom_tangent (l : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((l : ℝ) + 1) * (x ^ l * (1 - x)) ≤ 1 - x ^ (l + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hrec := mul_le_mul_of_nonneg_left ih hx
    have hmono := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (n := l + 1) hx hx1) (sub_nonneg.mpr hx1)
    simp only [Nat.cast_succ, pow_succ] at hrec hmono ⊢
    linear_combination hrec + hmono

private theorem atom_power_bound (k n : ℕ) :
    ((k : ℝ) + 1) ^ 3 * (node n ^ k) ^ 2 ≤ 8 * ((n : ℝ) + 1) ^ 6 := by
  let l := k / 2
  obtain ⟨hx, hx1⟩ := major_node_mem n
  have hl : (k : ℝ) + 1 ≤ 2 * ((l : ℝ) + 1) := by
    have hn : k + 1 ≤ 2 * (l + 1) := by unfold l; omega
    exact_mod_cast hn
  have hpow : (node n ^ k) ^ 2 ≤ (node n ^ l) ^ 3 := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one hx hx1 (by unfold l; omega)
  have ht : ((l : ℝ) + 1) * node n ^ l ≤ ((n : ℝ) + 1) ^ 2 := by
    have h := (atom_tangent l hx hx1).trans (sub_le_self _ (pow_nonneg hx _))
    have hgap : 1 - node n = 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [node, sub_sub_cancel]
    rw [hgap, ← mul_assoc, ← div_eq_mul_one_div, div_le_iff₀ (by positivity), one_mul] at h
    exact h
  calc
    ((k : ℝ) + 1) ^ 3 * (node n ^ k) ^ 2
        ≤ (2 * ((l : ℝ) + 1)) ^ 3 * (node n ^ l) ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hl 3) hpow (sq_nonneg _) (by positivity)
    _ = 8 * (((l : ℝ) + 1) * node n ^ l) ^ 3 := by ring
    _ ≤ 8 * (((n : ℝ) + 1) ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg hx l)) ht 3)
            (by norm_num)
    _ = 8 * ((n : ℝ) + 1) ^ 6 := by ring

/-- Every atom of the positive profile decays uniformly in its site index. -/
theorem probability_max (k n : ℕ) : probability k n ≤ 36 / Real.sqrt ((k : ℝ) + 1) := by
  let t := (k : ℝ) + 1
  let m := (n : ℝ) + 1
  have ht : 0 < t := by unfold t; positivity
  have hm : 0 < m := by unfold m; positivity
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hpow : t ^ 3 * (node n ^ k) ^ 2 ≤ 8 * m ^ 6 := atom_power_bound k n
  have hmass : t * Real.sqrt t * node n ^ k ≤ 6 * m ^ 3 := by
    refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      (by positivity : 0 ≤ 6 * m ^ 3) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt ht.le]
    have hm6 : 0 ≤ m ^ 6 := by positivity
    linear_combination hpow + 28 * hm6
  have hlo : 1 ≤ major k * (6 * t) :=
    (div_le_iff₀ (by positivity : 0 < 6 * t)).mp (major_lower k)
  have hscale := mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ 6 * m ^ 3)
  change (1 / m ^ 3 * node n ^ k) / major k ≤ 36 / Real.sqrt t
  rw [div_mul_eq_mul_div, one_mul, div_div, div_le_div_iff₀
    (mul_pos (pow_pos hm 3) (major_pos k)) hs]
  apply (mul_le_mul_iff_right₀ ht).mp
  linear_combination hmass + hscale

#print axioms probability_max

end Secondgen.Admission.OddURH

end
