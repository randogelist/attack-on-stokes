import ForwardTPC.Spine.Orthogonality

/-!
# A uniform progression estimate at cube cutoffs

At X = k³ there are at most k odd moduli. Summing the uniform
square-root error and multiplying by log k costs O(k^(5/2) log³ k).
The remaining factor log³ k / √k tends to zero.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

private theorem cube_log_bound {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log k ∧
      C * Real.log k * (1 + Real.log ((k^3 : ℕ) : ℝ))^2 ≤ ε * Real.sqrt k := by
  have hs := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by positivity : 0 < ε / (16 * C))
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (hs.and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)))
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  filter_upwards [eventually_ge_atTop N] with k hk
  obtain ⟨hb, hl⟩ := hY (k : ℝ) (hN.le.trans (Nat.cast_le.mpr hk))
  change 1 ≤ Real.log k at hl
  have hl0 : 0 ≤ Real.log k := zero_le_one.trans hl
  change ‖Real.log k ^ (3 : ℝ)‖ ≤ ε / (16 * C) * ‖(k : ℝ) ^ (1 / 2 : ℝ)‖ at hb
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hl0 3),
    ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_mul_eq_mul_div] at hb
  have hscale := (le_div_iff₀ (by positivity : 0 < 16 * C)).mp hb
  refine ⟨hl, ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 3 * Real.log k)
    (by linarith only [hl] : 1 + 3 * Real.log k ≤ 4 * Real.log k) 2
  calc
    _ ≤ C * Real.log k * (4 * Real.log k)^2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hC.le hl0)
    _ = (Real.log k)^3 * (16 * C) := by ring
    _ ≤ _ := hscale

theorem cubeBV_of_line (hl : NativeCharacterRate.PrimitiveLine) : CubeBV := by
  obtain ⟨C, hC, hrow⟩ := uniform_psiRow hl
  intro ε he
  filter_upwards [cube_log_bound hC he, eventually_ge_atTop (2 : ℕ)] with k hlog hk
  have hk3 : k ≤ k^3 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ k by omega) (by decide : 1 ≤ (3 : ℕ)))
  let A := (Finset.Icc 1 k).filter Odd
  let M := C * (Real.sqrt ((k^3 : ℕ) : ℝ) * (1 + Real.log ((k^3 : ℕ) : ℝ))^2)
  have hcard : A.card ≤ k := by
    have hc := Finset.card_le_card (Finset.filter_subset Odd (Finset.Icc 1 k))
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hsum : cubePsiError k ≤ (k : ℝ) * M := by
    calc
      _ ≤ ∑ _q ∈ A, M := by
        unfold cubePsiError
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hqk, ho⟩ := Finset.mem_filter.mp hq
        exact hrow (k^3) q (hk.trans hk3) ho ((Finset.mem_Icc.mp hqk).2.trans hk3)
      _ = (A.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by unfold M; positivity)
  have hsqrt : Real.sqrt ((k^3 : ℕ) : ℝ) = (k : ℝ) * Real.sqrt k := by
    rw [Nat.cast_pow, pow_succ (k : ℝ) 2, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg k)]
  calc
    _ ≤ Real.log k * ((k : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hlog.1)
    _ = (C * Real.log k * (1 + Real.log ((k^3 : ℕ) : ℝ))^2) *
        ((k : ℝ)^2 * Real.sqrt k) := by unfold M; rw [hsqrt]; ring
    _ ≤ (ε * Real.sqrt k) * ((k : ℝ)^2 * Real.sqrt k) :=
      mul_le_mul_of_nonneg_right hlog.2 (by positivity)
    _ = ε * (k : ℝ)^2 * (Real.sqrt k * Real.sqrt k) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg k), Nat.cast_pow]; ring

end AttackOnTPC.RHTPC
