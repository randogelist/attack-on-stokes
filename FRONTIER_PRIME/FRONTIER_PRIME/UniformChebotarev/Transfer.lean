import FRONTIER_PRIME.UniformChebotarev.Gap
import FRONTIER_PRIME.UniformChebotarev.Counting
import FRONTIER_PRIME.UniformChebotarev.ErrorScale

/-! Transfer from the Dedekind Chebyshev function to rational primes.
One factor D cancels when removing the normalization of the split mass. -/

namespace FrontierPrime.UC
open ES
set_option autoImplicit false

private theorem local_cost {m n v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hc : Nat.Coprime n m) (hv : 2 ≤ v) :
    |psi m n v - theta m n v| ≤ 2 * (degreeK m n : ℝ) * errorSize m n v := by
  have hlog : Real.log (v : ℝ) ≤ Real.log (2 * (v : ℝ)) :=
    Real.log_le_log (by exact_mod_cast (show 0 < v by omega)) (by linarith [Nat.cast_nonneg (α := ℝ) v])
  refine (psi_theta_gap hm hn hc hv).trans ?_
  rw [mul_assoc (2 * (degreeK m n : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    (Real.sqrt_nonneg _)).trans (error_floor m n hv)

theorem theta_bound {m n v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hc : Nat.Coprime n m)
    (hv : 2 ≤ v) {A : ℝ} (ha : 0 < A)
    (hp : |psi m n v - (v : ℝ)| ≤ A * errorSize m n v) :
    |theta m n v - (v : ℝ)| ≤
      (A + 2) * (degreeK m n : ℝ) * errorSize m n v := by
  have he : 0 ≤ errorSize m n v := zero_le_one.trans (error_one m n hv)
  have hD : A ≤ A * (degreeK m n : ℝ) :=
    le_mul_of_one_le_right ha.le (degree_real_ge_one m n)
  calc
    _ ≤ |theta m n v - psi m n v| + |psi m n v - (v : ℝ)| := abs_sub_le _ _ _
    _ ≤ 2 * (degreeK m n : ℝ) * errorSize m n v +
        A * (degreeK m n : ℝ) * errorSize m n v := by
      rw [abs_sub_comm (theta m n v)]
      exact add_le_add (local_cost hm hn hc hv) (hp.trans (mul_le_mul_of_nonneg_right hD he))
    _ = _ := by ring

theorem count_transfer {m n v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hc : Nat.Coprime n m)
    (hv : 2 ≤ v) {A : ℝ} (ha : 0 < A)
    (hp : ∀ t : ℕ, 2 ≤ t → t ≤ v → |psi m n t - (t : ℝ)| ≤ A * errorSize m n t) :
    |windowCount fullySplit m n 1 v - liPart 2 v / (degreeK m n : ℝ)| ≤
      ((A + 4) * (Real.log 2)⁻¹) * errorSize m n v := by
  let D := (degreeK m n : ℝ)
  let E := errorSize m n v
  let B := (A + 2) * D * E
  have hd : 1 ≤ D := degree_real_ge_one m n
  have he : 1 ≤ E := error_one m n hv
  have hd0 : 0 < D := zero_lt_one.trans_le hd
  have he0 : 0 < E := zero_lt_one.trans_le he
  have hB : 0 ≤ B := by unfold B; positivity
  have ht (t : ℕ) (h2 : 2 ≤ t) (htv : t ≤ v) : |theta m n t - (t : ℝ)| ≤ B :=
    (theta_bound hm hn hc h2 ha (hp t h2 htv)).trans
      (mul_le_mul_of_nonneg_left (errorSize_mono m n (by omega : 1 ≤ t) htv) (by positivity))
  have hcount := count_of_theta hv hB ht
  have hprod : 1 ≤ D * E := hd.trans (le_mul_of_one_le_right hd0.le he)
  have hcost : B + 2 ≤ (A + 4) * D * E := by unfold B; linarith only [hprod]
  have hl : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  refine le_of_mul_le_mul_left ?_ hd0
  have hid (x y : ℝ) : D * |x - y / D| = |D * x - y| := by
    calc
      _ = |D * (x - y / D)| := by rw [abs_mul, abs_of_pos hd0]
      _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hd0.ne']
  change D * |windowCount fullySplit m n 1 v - liPart 2 v / D| ≤ _
  rw [hid]
  exact hcount.trans ((mul_le_mul_of_nonneg_right hcost hl).trans_eq (by unfold D E; ring))

theorem uniform_of_psi (h : UniformPsi) : UniformChebotarev := by
  obtain ⟨A,ha,hA⟩ := h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(A + 4) * (Real.log 2)⁻¹, by positivity, ?_⟩
  intro m n hm he hn hs hc hRH v hv
  exact count_transfer hm hn hc hv ha (fun t ht _ => hA m n hm he hn hs hc hRH t ht)

end FrontierPrime.UC
