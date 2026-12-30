import CollatzDeltaOne.main

/-!
A short cut gives heavy predecessors in every ternary class up to the
stated rank. The proof keeps the large powers in the target symbolic.
A single word from the original full-depth window has too little mass.
-/
namespace CollatzDeltaOne.Positive.Single
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem scale_base (l : ℕ) (hl : 16 ≤ l) :
    (64 : ℝ) * (2 * (l : ℝ)) ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have hl' : (16 : ℝ) ≤ l := by exact_mod_cast hl
    rw [Nat.cast_succ, pow_succ]
    linarith only [hl', ih]

private theorem scale_power (q l : ℕ) (hq : 1 ≤ q) (hl : 16 ≤ l) :
    (64 : ℝ) * (2 * (l : ℝ)) ^ q ≤ 2 ^ (q*l) := by
  have hc : (64 : ℝ) ≤ 64 ^ q := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hq
  calc
    _ ≤ (64 : ℝ)^q * (2 * (l : ℝ))^q :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (64 * (2 * (l : ℝ)))^q := (mul_pow _ _ _).symm
    _ ≤ ((2 : ℝ)^l)^q := pow_le_pow_left₀ (by positivity) (scale_base l hl) q
    _ = _ := by rw [← pow_mul, Nat.mul_comm l q]

private theorem short_cut (q l s : ℕ) (hq : 1 ≤ q) (hl : 16 ≤ l) (hs : s ≤ q*l) :
    64 * ((2 * (l : ℝ))^q / 4^(q*l)) ≤ 1 / (2 : ℝ)^s := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity : 0 < (4 : ℝ)^(q*l))
    (by positivity : 0 < (2 : ℝ)^s)).mpr
  rw [one_mul]
  calc
    _ ≤ (2 : ℝ)^(q*l) * 2^(q*l) :=
      mul_le_mul (scale_power q l hq hl)
        (pow_le_pow_right₀ (by norm_num) hs) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]

private theorem large_L (k : ℕ) (hk : 3 ≤ k) : 16 ≤ (3 : ℕ)^k :=
  (show 16 ≤ (3 : ℕ)^3 by decide).trans (Nat.pow_le_pow_right (by decide) hk)

/-- Every node at depth at most QL meets the factor threshold. -/
theorem heavy_before {s : ℕ} (hs : s ≤ Q * L) (y : ℕ) :
    64 * weight ≤ Inverse.factor s y := by
  have hf : (1 / 2 ^ s : ℝ) ≤ Inverse.factor s y := by
    unfold Inverse.factor
    exact div_le_div_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) (by positivity)
  exact (short_cut Q L s (pow_pos (by decide : 0 < (2:ℕ)) 40)
    (large_L (2^34) (by decide)) hs).trans hf

theorem root_mem : 4 ∈ Inverse.layer 0 := (Inverse.mem_layer_iff 0 4).mpr rfl

theorem root_heavy : 64 * weight ≤ Inverse.factor 0 4 :=
  heavy_before (Nat.zero_le _) 4

open CollatzAP in
private theorem pivot_step (n : ℕ) (hn : n % 2 = 1) :
    orbit 3 (4*n+1) = orbit 1 n := by
  have h₁ : H (4*n+1) = 6*n+2 := by unfold H; split <;> omega
  have h₂ : H (6*n+2) = 3*n+1 := by unfold H; split <;> omega
  have h₃ : H (3*n+1) = H n := by unfold H; split <;> split <;> omega
  simp only [orbit, h₁, h₂, h₃]

open CollatzAP in
private theorem pivot_hit (j : ℕ) : orbit (2*(j+1)) (pivot j 5) = 4 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j.succ+1) = (2*j+1)+3 by omega, orbit_add,
      show pivot j.succ 5 = 4*pivot j 5 + 1 from rfl,
      pivot_step _ (pivot_odd j 5 (by decide)), ← orbit_add,
      show 2*j+1+1 = 2*(j+1) by omega]
    exact ih

-- Keep the large factor symbolic in the conclusion. Only the single
-- comparison 3^k ≤ l is specialized, outside the product with Q.
private theorem reach_cost (k q l : ℕ) (hq : q ≤ k+24) (hl : 3^k ≤ l) :
    2*3^q ≤ Q * l := by
  calc
    _ ≤ 2*3^(k+24) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hq)
    _ = (2*3^24) * 3^k := by rw [pow_add]; ring
    _ ≤ Q * 3^k := Nat.mul_le_mul_right _ (show 2*3^24 ≤ Q by unfold Q; norm_num)
    _ ≤ Q * l := Nat.mul_le_mul_left Q hl

/-- A bounded number of pivots from 5 realizes every class at these ranks. -/
theorem heavy_class (q a : ℕ) (hq : q ≤ 2^34 + 24) :
    ∃ s y : ℕ, y ∈ Inverse.layer s ∧ y % 3^q = a % 3^q ∧
      64 * weight ≤ Inverse.factor s y := by
  obtain ⟨j,hj,he⟩ := CollatzDensity.bounded_pivot_residue q a 5
  refine ⟨2*(j+1),CollatzAP.pivot j 5,(Inverse.mem_layer_iff _ _).mpr (pivot_hit j),he,?_⟩
  have hstep : j+1 ≤ 3^q := hj
  have hl : (3:ℕ)^(2^34 : ℕ) ≤ L := Nat.le_refl L
  have hc := reach_cost (2^34) q L hq hl
  exact heavy_before ((Nat.mul_le_mul_left 2 hstep).trans hc) (CollatzAP.pivot j 5)

private theorem window_ratio (q l : ℕ) (hq : 0 < q) (hl : 16 ≤ l) :
    (3 : ℝ)^q / 2^(2*(q*l)) < (2 * (l : ℝ))^q / 4^(q*l) := by
  have hl' : (16 : ℝ) ≤ l := by exact_mod_cast hl
  have hb : (3 : ℝ) < 2 * (l : ℝ) := by linarith only [hl']
  rw [pow_mul (2 : ℝ) 2 (q*l), show (2 : ℝ)^2 = 4 by norm_num]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hb (by norm_num) hq.ne') (by positivity)

-- Rewrite the denominator while the depth and both parameters are
-- variables. No conversion under a specialized power of two is needed.
private theorem factor_window (q l t y : ℕ) (ht : t = depthAt q l)
    (ho : Inverse.odds t y = q) (hq : 0 < q) (hl : 16 ≤ l) :
    Inverse.factor t y < (2 * (l : ℝ))^q / 4^(q*l) := by
  unfold Inverse.factor
  rw [ho, ht, depthAt]
  exact window_ratio q l hq hl

/-- At the original depth 2QL, each Q-odd-step path has weight
3^Q / 4^(QL), which is already smaller than the unscaled target. -/
theorem window_factor_lt {y : ℕ} (ho : Inverse.odds depth y = Q) :
    Inverse.factor depth y < weight :=
  factor_window Q L depth y (Eq.refl depth) ho
    (pow_pos (by decide : 0 < (2:ℕ)) 40)
    (large_L (2^34) (by decide))

theorem window_not_heavy {y : ℕ} (ho : Inverse.odds depth y = Q) :
    ¬ 64 * weight ≤ Inverse.factor depth y := by
  have h : weight ≤ 64 * weight := le_mul_of_one_le_left weight_pos.le (by norm_num)
  exact not_le_of_gt ((window_factor_lt ho).trans_le h)

end CollatzDeltaOne.Positive.Single
