import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.PrimeSums

/-!
# Interpolation between integer fourth powers

A one-sided bound on each coefficient controls upward changes in the
prefix slope. We use the lower endpoint if the slope is high at N,
and the upper endpoint otherwise.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open Filter

private def slope (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), v k

private def total (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, slope v k

private theorem as_mean (v : ℕ → ℝ) (n : ℕ) :
    riesz v n = total v n / (n : ℝ) :=
  (prefix_eq_riesz v n).symm

private theorem range_bound (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) (B : ℝ)
    (hf : ∀ k, i ≤ k → k < j → f k ≤ B) :
    (∑ k ∈ Finset.range j, f k) - (∑ k ∈ Finset.range i, f k) ≤
      ((j : ℝ) - (i : ℝ)) * B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add, add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left]
  calc
    _ ≤ ∑ _k ∈ Finset.range d, B := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have := Finset.mem_range.mp hk
      exact hf (i + k) (by omega) (by omega)
    _ = _ := by simp

private theorem block {v : ℕ → ℝ} {u n b : ℕ} {B E : ℝ}
    (hu : u ≤ n) (hb : n ≤ b) (hB : 0 ≤ B)
    (hcoeff : ∀ k : ℕ, u < k → k ≤ b → v k ≤ B)
    (left : (u : ℝ)^2 / 2 - E ≤ total v u)
    (right : (b : ℝ)^2 / 2 - E ≤ total v b) :
    (n : ℝ)^2 / 2 - E - ((b : ℝ) - (u : ℝ))^2 * B ≤ total v n := by
  have hu' : (u : ℝ) ≤ n := by exact_mod_cast hu
  have hb' : (n : ℝ) ≤ b := by exact_mod_cast hb
  have gap : 0 ≤ (b : ℝ) - u := sub_nonneg.mpr (hu'.trans hb')
  have step (i j : ℕ) (hi : u ≤ i) (hij : i ≤ j) (hj : j ≤ b) :
      slope v j - slope v i ≤ ((b : ℝ) - u) * B := by
    have h := range_bound v (Nat.succ_le_succ hij) B
      (fun k hk hk' => hcoeff k (by omega) (by omega))
    rw [Nat.cast_succ, Nat.cast_succ] at h
    have hi' : (u : ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (j : ℝ) ≤ b := by exact_mod_cast hj
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hi', hj']) hB)
  rcases le_total (n : ℝ) (slope v n) with high | low
  · have h := range_bound (fun k => -slope v k) hu (((b : ℝ) - u) * B - n)
      (fun k hk hk' => by linarith only [high, step k n hk hk'.le hb])
    simp only [Finset.sum_neg_distrib] at h
    have cost := mul_le_mul_of_nonneg_right
      (sub_le_sub_left hb' (0 : ℝ)) (mul_nonneg gap hB)
    unfold total at left ⊢
    linarith only [h, left, cost, sq_nonneg ((n : ℝ) - u)]
  · have h := range_bound (slope v) hb ((n : ℝ) + ((b : ℝ) - u) * B)
      (fun k hk hk' => by linarith only [low, step n k hu hk hk'.le])
    have cost := mul_le_mul_of_nonneg_right
      (sub_le_sub_left hu' (0 : ℝ)) (mul_nonneg gap hB)
    unfold total at right ⊢
    linarith only [h, right, cost, sq_nonneg ((b : ℝ) - n)]

private theorem choose_block (n : ℕ) :
    ∃ m : ℕ, m ^ 4 ≤ n ∧ n < (m + 1) ^ 4 := by
  have ex : ∃ m : ℕ, n < (m + 1) ^ 4 := by
    have grow (l : ℕ) : n < (n + 1) ^ (l + 1) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [pow_succ, Nat.mul_add, Nat.mul_one]
        omega
    exact ⟨n, grow 3⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  generalize he : Nat.find ex = m
  cases m with
  | zero => simp
  | succ k =>
    have hk : k < Nat.find ex := by omega
    exact le_of_not_gt (Nat.find_min ex hk)

private theorem fourth_bounds {m n : ℕ} (hm : 1 ≤ m) (hu : m^4 ≤ n) :
    (((m+1)^4 : ℕ) : ℝ) ≤ 16 * (n : ℝ) ∧
    ((((m+1)^4 : ℕ) : ℝ) - ((m^4 : ℕ) : ℝ))^2 ≤
      225 * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ)/2) := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : (m : ℝ)^4 ≤ n := by exact_mod_cast hu
  have h2 : (m : ℝ)^2 ≤ (m : ℝ)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr h)]
  have h1 : (m : ℝ) ≤ (m : ℝ)^2 := by
    linarith only [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (sub_nonneg.mpr h)]
  have h3 : (m : ℝ)^3 ≤ (m : ℝ)^4 := by
    nlinarith only [mul_nonneg (show 0 ≤ (m : ℝ)^3 by positivity) (sub_nonneg.mpr h)]
  push_cast
  constructor
  · linarith only [h, h1, h2, h3, h4]
  · have gap : 0 ≤ ((m : ℝ) + 1)^4 - (m : ℝ)^4 := by
      linarith only [h, h1, h2]
    have hg : ((m : ℝ) + 1)^4 - (m : ℝ)^4 ≤ 15 * (m : ℝ)^3 := by
      linarith only [h, h1, h2]
    have hs : (m : ℝ)^2 ≤ Real.sqrt (n : ℝ) := by
      apply (sq_le_sq₀ (sq_nonneg (m : ℝ)) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      linarith only [h4]
    rw [← Real.sqrt_eq_rpow]
    calc
      _ ≤ (15 * (m : ℝ)^3)^2 := pow_le_pow_left₀ gap hg 2
      _ = 225 * (m : ℝ)^4 * (m : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) hs
        (sq_nonneg _) (by positivity)

private theorem log_bound {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log x ≤ x ^ t / t := by
  apply (le_div_iff₀ ht).mpr
  have h := Real.log_le_sub_one_of_pos (show 0 < x ^ t by positivity)
  rw [Real.log_rpow hx] at h
  linarith

private theorem absorb {n b u : ℕ} {a D : ℝ} (ha : 1/2 < a) (hD : 0 ≤ D)
    (hn : 0 < n) (hb : 0 < b) (h16 : (b : ℝ) ≤ 16 * (n : ℝ))
    (hgap : ((b : ℝ) - u)^2 ≤ 225 * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ)/2)) :
    ((b : ℝ) - u)^2 * (D * Real.log (b : ℝ)) ≤
      (225 * D * (16 : ℝ) ^ (a - 1/2) / (a - 1/2)) * (n : ℝ) ^ a * n := by
  have ht : 0 < a - 1/2 := by linarith
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg b) h16 ht.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (Nat.cast_nonneg n)] at hp
  have hlog := (log_bound (show 0 < (b : ℝ) by positivity) ht).trans
    (div_le_div_of_nonneg_right hp ht.le)
  calc
    _ ≤ 225 * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ)/2) *
        (D * ((16 : ℝ) ^ (a - 1/2) * (n : ℝ) ^ (a - 1/2) / (a - 1/2))) :=
      mul_le_mul hgap (mul_le_mul_of_nonneg_left hlog hD)
        (mul_nonneg hD (Real.log_nonneg (by exact_mod_cast (show 1 ≤ b from hb)))) (by positivity)
    _ = _ := by
      have hh : (n : ℝ) ^ ((1 : ℝ)/2) * (n : ℝ) ^ (a - 1/2) = (n : ℝ)^a := by
        rw [← Real.rpow_add (by positivity : 0 < (n : ℝ))]
        ring_nf
      rw [← hh]
      ring

/-- A fixed power loss above 1/2 absorbs the gap between successive fourth powers. -/
theorem interpolate {v : ℕ → ℝ} {a : ℝ} (ha : 1/2 < a)
    (hv : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, v n ≤ D * Real.log (n : ℝ))
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      ((m^4 : ℕ) : ℝ) / 2 - C * ((m^4 : ℕ) : ℝ)^a ≤ riesz v (m^4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, (N:ℝ) / 2 - C * (N:ℝ)^a ≤ riesz v N := by
  obtain ⟨D, hD, hv⟩ := hv
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  have ht : 0 < a - 1/2 := by linarith
  let L := C * (16 : ℝ)^a * 16
  let R := 225 * D * (16 : ℝ) ^ (a - 1/2) / (a - 1/2)
  refine ⟨L + R, by unfold L R; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((M + 1)^4)] with n hn
  obtain ⟨m, hu, hb⟩ := choose_block n
  have hm : M + 1 ≤ m := by
    by_contra! hlt
    have hle : m + 1 ≤ M + 1 := by omega
    have le : (m + 1)^4 ≤ (M + 1)^4 := Nat.pow_le_pow_left hle 4
    omega
  have hpos : 0 < m := by omega
  have hn0 : 0 < n := (show 0 < m^4 by positivity).trans_le hu
  have hn' : 0 < (n : ℝ) := by positivity
  have hb0 : 0 < (m + 1)^4 := by positivity
  obtain ⟨h16, hgap⟩ := fourth_bounds hpos hu
  have endpoint (k : ℕ) (hk : m ≤ k) (hle : k ≤ m + 1) :
      ((k^4 : ℕ) : ℝ)^2 / 2 - L * (n : ℝ)^a * n ≤ total v (k^4) := by
    have hk0 : 0 < k := by omega
    have e := hM k (by omega)
    rw [as_mean] at e
    have e' := (le_div_iff₀ (by positivity : 0 < ((k^4 : ℕ) : ℝ))).mp e
    have hkn : ((k^4 : ℕ) : ℝ) ≤ 16 * (n : ℝ) := by
      refine le_trans ?_ h16
      exact_mod_cast (Nat.pow_le_pow_left hle 4)
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hkn (by linarith : 0 ≤ a)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (Nat.cast_nonneg n)] at hpow
    have hcost : C * ((k^4 : ℕ) : ℝ)^a * ((k^4 : ℕ) : ℝ) ≤ L * (n : ℝ)^a * n := by
      calc
        _ ≤ C * ((16 : ℝ)^a * (n : ℝ)^a) * (16 * (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hkn (by positivity) (by positivity)
        _ = _ := by unfold L; ring
    linarith only [e', hcost]
  have hlog : 0 ≤ Real.log (((m+1)^4 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ (m+1)^4 from hb0))
  have hc := block (v := v) hu hb.le (mul_nonneg hD hlog)
    (fun k hk hk' => (hv k).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hk))
        (by exact_mod_cast hk')) hD))
    (endpoint m le_rfl (by omega)) (endpoint (m+1) (by omega) le_rfl)
  have he := absorb ha hD hn0 hb0 h16 hgap
  rw [as_mean, le_div_iff₀ hn']
  unfold R
  linarith only [hc, he]

end Secondgen.Admission.OddURH.SplitPNT

end
