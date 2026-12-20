import RHRedWeakPNT.Spine.Defs
import KTheta6N.Spine.PNTA_Consequences

/-!
Prime powers can be discarded uniformly because the unrestricted Chebyshev
error dominates the error in each residue. A relative error of 1/4 at two
scales then gives a prime in the dyadic interval.
-/

noncomputable section
namespace RHRedWeakPNT

open Filter Finset Real
open ArithmeticFunction hiding log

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

/-- Preserve the common cutoff in the passage from ψ to θ. -/
theorem uniformTheta {M A : ℕ} (h : UniformAP psiAP M A) : UniformAP thetaAP M A := by
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), negligiblePrimePowers A hε,
    eventually_ge_atTop (1 : ℝ)] with x hψ he hx k hk hq a ha ha'
  have hp := hψ k hk hq a ha ha'
  have hφ : ((M ^ k).totient : ℝ) ≤ Real.log x ^ A :=
    (Nat.cast_le.mpr (Nat.totient_le (M ^ k))).trans hq
  have hb : ((M ^ k).totient : ℝ) * |psiAP (M ^ k) a x - thetaAP (M ^ k) a x|
      ≤ ε / 2 * x :=
    (mul_le_mul hφ (primePowerError _ _ hx) (abs_nonneg _)
      (pow_nonneg (Real.log_nonneg hx) A)).trans he
  rw [← abs_of_nonneg (Nat.cast_nonneg (M ^ k).totient : (0 : ℝ) ≤ _),
    ← abs_mul, mul_sub] at hb
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  obtain ⟨hpl, hpu⟩ := abs_le.mp hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem prime_of_theta_lt {q : ℕ} (hq : 1 < q) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (ht : thetaAP q 1 x < thetaAP q 1 y) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  by_contra hn
  apply ht.ne
  unfold thetaAP
  apply sum_subset
  · intro p hp
    obtain ⟨hp', hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp').trans (Nat.floor_mono hxy)), hpr⟩
  · intro p hp hnot
    obtain ⟨hp', hpr⟩ := mem_filter.mp hp
    by_cases he : p % q = 1
    · exfalso
      apply hn
      refine ⟨p, hpr, ?_, ?_, (Nat.le_floor_iff (hx.trans hxy)).mp (mem_Iic.mp hp')⟩
      · simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq] using he
      · exact lt_of_not_ge fun hpx =>
          hnot (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hx).mpr hpx), hpr⟩)
    · exact if_neg he

/-- U may be arbitrarily large relative to W. -/
theorem exists_prime_dyadic (M A : ℕ) [NeZero M] (hM : 4 ∣ M)
    (h : UniformAP thetaAP M A) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + Real.log 2 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h (1 / 4) (by norm_num))
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop X),
    eventually_ge_atTop (0 : ℝ)] with W hw hw0 k hk hq U hu
  have hm : 1 < M := lt_of_lt_of_le (by decide : 1 < 4)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hM)
  have hq1 : 1 < M ^ k := one_lt_pow₀ hm (by omega)
  have hx := Real.exp_pos U
  have hxy : Real.exp U ≤ 2 * Real.exp U := by linarith
  have hxX : X ≤ Real.exp U := hw.trans (Real.exp_le_exp.mpr hu)
  have hg (y : ℝ) (hy : Real.exp U ≤ y) :
      |((M ^ k).totient : ℝ) * thetaAP (M ^ k) 1 y - y| ≤ 1 / 4 * y := by
    have hu' : U ≤ Real.log y := by
      simpa only [Real.log_exp] using Real.log_le_log hx hy
    exact hX y (hxX.trans hy) k hk
      (hq.trans (pow_le_pow_left₀ hw0 (hu.trans hu') A)) 1 (by simp) hq1
  have hlt : thetaAP (M ^ k) 1 (Real.exp U) < thetaAP (M ^ k) 1 (2 * Real.exp U) := by
    by_contra! hle
    have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (M ^ k).totient)
    linarith [(abs_le.mp (hg _ le_rfl)).2, (abs_le.mp (hg _ hxy)).1]
  obtain ⟨p, hp, hpq, hpl, hpu⟩ := prime_of_theta_lt hq1 hx.le hxy hlt
  refine ⟨p, hp, hpq, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log hx hpl
  · have hh := Real.log_le_log (hx.trans hpl) hpu
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne', Real.log_exp, add_comm] at hh

/-- The window required by RH-RED, with an explicit uniform estimate as input. -/
theorem exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] (hM : 4 ∣ M)
    (h : UniformAP thetaAP M A) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → (M : ℝ) ^ k ≤ W ^ A →
      ∀ U ∈ Set.Icc W (W ^ A), ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧
        Real.log p ∈ Set.Icc U (U + W) := by
  filter_upwards [exists_prime_dyadic M A hM h, eventually_ge_atTop (Real.log 2)]
    with W H hw k hk hq U hu
  obtain ⟨p, hp, hmod, hl, hr⟩ := H k hk (by simpa only [Nat.cast_pow] using hq) U hu.1
  exact ⟨p, hp, hmod, hl.le, hr.trans (by linarith)⟩

end RHRedWeakPNT
