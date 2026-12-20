import RHRedWeakPNT.Spine.Projection
import RHRedWeakPNT.Spine.Saving

/-!
The comparison and prime-power bounds are extracted from the original Uniform
and Window modules. Only the difference between the two levels is needed.
The elementary filter identity below avoids importing PNTA_Consequences.
-/

namespace RHRedPrimeRoot
open RHRedWeakPNT Filter Finset Real
open ArithmeticFunction hiding log

private theorem filter_prime_Iic_eq_Icc (n : ℕ) :
    (Iic n).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [mem_filter, mem_Iic, mem_Icc]
  exact ⟨fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- This bound has no dependence on the progression. -/
theorem primePowerError (q a : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP q a x - thetaAP q a x| ≤ 2 * √x * Real.log x := by
  have heq : psiAP q a x - thetaAP q a x =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), if n % q = a then Λ n else 0 := by
    unfold psiAP thetaAP
    rw [filter_prime_Iic_eq_Icc, sum_filter, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · simp [hn, vonMangoldt_apply_prime hn]
    · simp [hn]
  have hn : 0 ≤ psiAP q a x - thetaAP q a x := by
    rw [heq]
    exact sum_nonneg fun n _ => by
      split_ifs
      · exact vonMangoldt_nonneg
      · exact le_rfl
  rw [abs_of_nonneg hn, heq]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ from by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega]
  exact sum_le_sum fun n _ => by
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg

private theorem negligiblePrimePowers (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A * (2 * √x * Real.log x) ≤ ε / 2 * x := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((A + 1 : ℕ) : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show 0 < ε / 4 by positivity)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with x he hx
  have hlog := Real.log_nonneg hx
  have hp : Real.log x ^ (A + 1) ≤ ε / 4 * √x := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg
      (pow_nonneg hlog (A + 1)), Real.norm_of_nonneg (Real.sqrt_nonneg x)] using he
  calc
    _ = 2 * √x * Real.log x ^ (A + 1) := by rw [pow_succ]; ring
    _ ≤ 2 * √x * (ε / 4 * √x) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ε / 2 * x := by
      rw [show 2 * √x * (ε / 4 * √x) = ε / 2 * (√x) ^ 2 by ring,
        Real.sq_sqrt (by linarith : 0 ≤ x)]

/-- After summing at most (log x)^A characters we retain B powers of log x. -/
theorem level_comparison (M A B : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      ((M ^ k : ℕ) : ℝ) ≤ Real.log x ^ A →
      ∀ a : ℕ, a.Coprime M → a < M ^ k →
        |((M ^ k).totient : ℝ) * psiAP (M ^ k) a x -
          ((M ^ 2).totient : ℝ) * psiAP (M ^ 2) (a % (M ^ 2)) x| ≤
          x / Real.log x ^ B := by
  filter_upwards [twisted_saving A (A + B), eventually_gt_atTop (1 : ℝ)]
    with x hχ hx k hk hq a ha ha'
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have he : 0 ≤ x / Real.log x ^ (A + B) := by positivity
  refine (comparison M hM k hk x a ha ha' _ he
    (fun χ h => hχ (M ^ k) χ hq h)).trans ?_
  refine (mul_le_mul_of_nonneg_right hq he).trans_eq ?_
  rw [pow_add]
  field_simp <;> ring

theorem one_lt_base {M : ℕ} [NeZero M] (hM : 4 ∣ M) : 1 < M :=
  lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_of_dvd (NeZero.pos M) hM)

/-- Uniform transfer at the single residue used in the data construction. -/
theorem transfer_theta (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ y : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      ((M ^ k : ℕ) : ℝ) ≤ Real.log y ^ A →
      |((M ^ k).totient : ℝ) * thetaAP (M ^ k) 1 y -
        ((M ^ 2).totient : ℝ) * psiAP (M ^ 2) 1 y| ≤ y / 50 := by
  have hm := one_lt_base hM
  have hQ : 1 < M ^ 2 := one_lt_pow₀ hm (by decide)
  filter_upwards [level_comparison M A 1 hM,
    negligiblePrimePowers A (show (0 : ℝ) < 1 / 50 by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with y hcomp hp hl hy k hk hq
  have hq1 : 1 < M ^ k := one_lt_pow₀ hm (by omega)
  have hc := hcomp k hk hq 1 (by simp) hq1
  rw [Nat.mod_eq_of_lt hQ, pow_one] at hc
  have hφ : ((M ^ k).totient : ℝ) ≤ Real.log y ^ A :=
    (Nat.cast_le.mpr (Nat.totient_le _)).trans hq
  have he : ((M ^ k).totient : ℝ) * |psiAP (M ^ k) 1 y - thetaAP (M ^ k) 1 y|
      ≤ 1 / 50 / 2 * y :=
    (mul_le_mul hφ (primePowerError _ _ hy.le) (abs_nonneg _)
      (pow_nonneg (Real.log_nonneg hy.le) A)).trans hp
  rw [← abs_of_nonneg (Nat.cast_nonneg (M ^ k).totient : (0 : ℝ) ≤ _),
    ← abs_mul, mul_sub] at he
  have hy0 := zero_lt_one.trans hy
  have hs : y / Real.log y ≤ y / 100 :=
    div_le_div_of_nonneg_left hy0.le (by norm_num) hl
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp (hc.trans hs)
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform upper bound at the left endpoint. Its constant depends only on M. -/
theorem theta_upper (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      ((M ^ k : ℕ) : ℝ) ≤ Real.log x ^ A →
      ((M ^ k).totient : ℝ) * thetaAP (M ^ k) 1 x ≤
        (((M ^ 2).totient : ℝ) * (Real.log 4 + 4) + 1) * x := by
  filter_upwards [transfer_theta M A hM, eventually_ge_atTop (0 : ℝ)]
    with x h hx k hk hq
  have hb : psiAP (M ^ 2) 1 x ≤ Chebyshev.psi x := by
    rw [psiAP, Chebyshev.psi,
      show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ from by
        ext n
        simp only [mem_Ioc, mem_Icc]
        omega]
    refine sum_le_sum fun n _ => ?_
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg
  have hu := mul_le_mul_of_nonneg_left (hb.trans (Chebyshev.psi_le_const_mul_self hx))
    (Nat.cast_nonneg (M ^ 2).totient : (0 : ℝ) ≤ _)
  linarith only [hu, hx, (abs_le.mp (h k hk hq)).2]

end RHRedPrimeRoot
