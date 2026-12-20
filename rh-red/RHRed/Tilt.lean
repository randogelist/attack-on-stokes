import RHRed.Strip
import Lib.Analytic.QuadraticTwist.ZeroFreeTwist

/-!
The twist application below adapts Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean
from the compact GRH proof by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. See the compact project's NOTICE and LICENSE (Apache 2.0).
We change the interpolation argument and retain the theta estimates.
-/

namespace RHRed.Strip
open Complex Set HadamardThreeLines

/-- On the fixed strip the boundary ratio is exactly T. One exponential
    removes that ratio. No supremum, rescaling or vector-valued case is needed. -/
theorem tilt (H : Boundary) {f : ℂ → ℂ} {z : ℂ} {a T : ℝ} (hT : 1 ≤ T) (ha : 0 < a)
    (hz : z.re ∈ Ioo (1/2 : ℝ) 2) (hd : DiffContOnCl ℂ f (verticalStrip (1/2) 2))
    (hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 2⁻¹ 2))
    (hl : ∀ w : ℂ, w.re = 1/2 → ‖f w‖ ≤ a)
    (hr : ∀ w : ℂ, w.re = 2 → ‖f w‖ ≤ a / T) :
    ‖f z‖ ≤ a / T ^ ((2 * z.re - 1) / 3) := by
  have hp := lt_of_lt_of_le zero_lt_one hT
  let e (w : ℂ) := Complex.exp (↑(Real.log T / 3) * (2 * w - 1))
  have he (w : ℂ) : ‖e w‖ = T ^ ((2 * w.re - 1) / 3) := by
    unfold e
    rw [Real.rpow_def_of_pos hp, Complex.norm_exp]
    congr 1
    simp
    ring
  have de : Differentiable ℂ e := by unfold e; fun_prop
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hp _), mul_comm, ← he, ← norm_smul]
  refine H (g := fun w => e w • f w) (z := z) ha hz (de.diffContOnCl.smul hd) ?_ ?_ ?_
  · obtain ⟨M, hM⟩ := hB
    refine ⟨T * M, fun w hw => ?_⟩
    rw [norm_smul, he]
    exact mul_le_mul (Real.rpow_le_self_of_one_le hT (by linarith [hw.2]))
      (hM ⟨w, (show w.re ∈ Set.Icc (2 : ℝ)⁻¹ 2 by simpa only [one_div] using hw), rfl⟩)
      (norm_nonneg _) hp.le
  · intro w hw
    rw [norm_smul, he, hw]
    norm_num
    exact hl w hw
  · intro w hw
    rw [norm_smul, he, hw, show (2 * (2 : ℝ) - 1) / 3 = 1 by norm_num,
      Real.rpow_one, mul_comm]
    exact (le_div_iff₀ hp).mp (hr w hw)

seal Finset.univ Finset.sum Finset.prod

open ArithmeticFunction DirichletCharacter Complex Moebius Finset Real ZMod vonMangoldt LSeries
  Filter jacobiSym legendreSym MeasureTheory Nat NumberTheorySymbols


variable (j : Fin 2)

open Set HadamardThreeLines in
/-- Three lines: for j ≤ 1, some C gives |Γ_j(s)|² ≤ C T^(−2η) whenever χ ≠ 1 is primitive mod q
≤ T² of parity j, L(s, χ) = 0, 1/2 + 9η ≤ re s ≤ 1, and the integrals `thetaTailIntegral` from 1/T
of the theta series of χ and μχ total at most T^(2η). -/
theorem tiltZero (H : Boundary) : ∃ C,
  ∀ {η T : ℝ} {q} [NeZero q] {χ : DirichletCharacter ℂ q} {s}, 0 < η → χ.IsPrimitive → χ ≠ 1 →
  χ (-1) = (-1) ^ j.1 → 0 < T → q ≤ T ^ 2 → thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j
  (fun n ↦ χ n * μ n) T⁻¹ ≤ T ^ (2 * η) → χ.LFunction s = 0 → 1 / 2 + 9 * η ≤ s.re → s.re ≤ 1 →
  ‖gaussianMellin j s‖ ^ 2 ≤ C / T ^ (2 * η) := (@gaussianMellin_differentiableOn_and_bdd j).2.imp'
  (9 + · ^ 2) fun G g η T q _ χ s _ hχ h1 hp hT hq J Z _ _ ↦ by
  have T1 := (one_le_sq_iff₀ hT.le).1 (hq.trans' (by simp [succ_le_iff]))
  obtain ⟨n, X⟩ := norm_mul_moebius_le_one χ,
    one_le_pow₀ (one_le_rpow T1 (by bound : 0 ≤ 2 * η)) (n := 2)
  -- `mellin f` is the Mellin transform of `f`, the series for `χ μ` cut at `1 / T`; `B` bounds it
  let f := (Ioi T⁻¹).indicator (gaussianTheta j fun n ↦ χ n * μ n)
  obtain ⟨⟨p, _, A⟩, b, _, B⟩ := mellin_differentiableOn_and_bounded
    (norm_gaussianTheta_char_le h1 hp), mellin_differentiableOn_and_bounded (D := 3 * T) (f := f)
    fun {t} k ↦ by
    by_cases i : T⁻¹ < t <;> simp [f, i, hT.le, exp_pos]
    grw [(summable_and_norm_gaussianTheta_le n k).2, mul_right_comm, ← div_inv_eq_mul _ T, i]
  let a := (9 + G ^ 2) * (T ^ (2 * η)) ^ 2
  have e w : mellin f w = _ := @indicator_smul .. ▸ setIntegral_indicator (by simp)
  refine .trans (.trans_eq' (tilt H (z := s) (a := a) T1
    (by unfold a; positivity) ⟨by linarith, by linarith⟩ ((((@gaussianMellin_differentiableOn_and_bdd j).1.fun_pow
    2).fun_sub (p.fun_mul b)).mono (closure_preimage_re _ ▸ by grind [closure_Ioo])).diffContOnCl
    ⟨_, forall_mem_image.2 fun z k ↦ norm_sub_le_of_le (by simp; grw [g z k]) (norm_mul_le_of_le
    (A z k) (B z k))⟩ ?_ ?_) (by simp [mellin_gaussianTheta_char, *, show 0 < s.re by bound])) ?_
  any_goals intro z (hz : _ = _)
  -- on `re z = 1/2`: bound `mellin f` and `Γ_j L` by tail integrals; then use `J`
  · have N r g (k : 0 ≤ r) : _ ≤ thetaTailIntegral j g r := (norm_integral_le_integral_norm fun t ↦
      ofReal t ^ (z - 1) • gaussianTheta j g t).trans_eq (setIntegral_congr_fun (by simp) fun t
      i ↦ by norm_num [hz, rpow_neg, k.trans_lt i, le_of_lt, sqrt_eq_rpow]; ring)
    grw [norm_sub_le, norm_mul, norm_pow, g, e, inter_eq_right.2, N, mellin, N,
      thetaTailIntegral_zero_le_two_mul h1 hp hχ
      hT, two_mul_le_add_sq, pow_add_pow_le, J] <;> norm_num [hz] <;> first | positivity | nlinarith
  -- on `re z = 2`: `Γ_j² - Γ_j L · mellin f = Γ_j L ∫_0^{1/T} θ^μ(t) t ^ z dt / t`
  · have I := (integrableOn_exp_neg_Ioi 0).const_mul 3
    have P {c} h t k : ‖ofReal t ^ (z - 1) • gaussianTheta j c t‖ ≤ 3 * rexp (-t) :=
      (norm_mul_le_of_le
      le_rfl (summable_and_norm_gaussianTheta_le h k).2).trans_eq (by norm_num [k, hz]; field)
    erw [sq, ← mul_one (_ * _), ← mul_mu_eq_one χ, mul_mul_mul_comm, ← mellin_gaussianTheta,
      ← mellin_gaussianTheta n]
    grw [← mul_sub, e, norm_mul, mellin, norm_integral_le_of_norm_le I (ae_restrict_of_forall_mem _
      (P _)), integral_const_mul, integral_exp_neg_Ioi_zero, mellin, ← setIntegral_sdiff _
      (I.mono' (by fun_prop [gaussianTheta, gaussianMonomial]) (ae_restrict_of_forall_mem _ (P n))),
      norm_setIntegral_le_of_norm_le_const _ fun t j ↦ by grw [P n t j.1, ← j.1.out]]
    all_goals simp [hT.le, field] <;> nlinarith
  simp (disch := positivity) [← log_le_log_iff, a, field]
  nlinarith [log_nonneg T1]


theorem tiltedBound : ∃ C,
  ∀ {η T : ℝ} {q} [NeZero q] {χ : DirichletCharacter ℂ q} {s}, 0 < η → χ.IsPrimitive → χ ≠ 1 →
  χ (-1) = (-1) ^ j.1 → 0 < T → q ≤ T ^ 2 → thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j
  (fun n ↦ χ n * μ n) T⁻¹ ≤ T ^ (2 * η) → χ.LFunction s = 0 → 1 / 2 + 9 * η ≤ s.re → s.re ≤ 1 →
  ‖gaussianMellin j s‖ ^ 2 ≤ C / T ^ (2 * η) := tiltZero j vertical

theorem finiteBound : ∃ C,
  ∀ {η T : ℝ} {q} [NeZero q] {χ : DirichletCharacter ℂ q} {s}, 0 < η → χ.IsPrimitive → χ ≠ 1 →
  χ (-1) = (-1) ^ j.1 → 0 < T → q ≤ T ^ 2 → thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j
  (fun n ↦ χ n * μ n) T⁻¹ ≤ T ^ (2 * η) → χ.LFunction s = 0 → 1 / 2 + 9 * η ≤ s.re → s.re ≤ 1 →
  ‖gaussianMellin j s‖ ^ 2 ≤ C / T ^ (2 * η) := tiltZero j finite

end RHRed.Strip
