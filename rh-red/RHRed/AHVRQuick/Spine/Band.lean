import Mathlib

/-!
For A09 it suffices to find arbitrarily late small upper values of the
remainder, provided the one-sided differences cover a factor-two band.
-/

namespace RHRed.AHVRQuick

open Filter

private theorem exists_dyadic_band {x y : ℝ} (hx : 0 < x) (hy : 2 * x ≤ y) :
    ∃ n : ℕ, 2 * ((2 : ℝ) ^ n * x) ≤ y ∧ y ≤ 4 * ((2 : ℝ) ^ n * x) := by
  have h2x : 0 < 2 * x := by positivity
  have hratio : 1 ≤ y / (2 * x) := (le_div_iff₀ h2x).2 (by simpa using hy)
  obtain ⟨n, hl, hr⟩ := exists_nat_pow_near hratio (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n, ?_, ?_⟩
  · calc
      _ = (2 : ℝ) ^ n * (2 * x) := by ring
      _ ≤ y := (le_div_iff₀ h2x).1 hl
  · rw [pow_succ] at hr
    calc
      y ≤ (2 : ℝ) ^ n * 2 * (2 * x) := ((div_lt_iff₀ h2x).1 hr).le
      _ = _ := by ring

private theorem eventually_nonpos_of_band {F R : ℝ → ℝ}
    (hsmall : ∀ t : ℝ, 0 < t → ∀ A : ℝ, ∃ y ≥ A, R y < t)
    (hstep : ∀ᶠ x in atTop, F x ≤ R x ∧
      ∀ y : ℝ, 2 * x ≤ y → y ≤ 4 * x → F x ≤ F y) :
    ∀ᶠ x in atTop, F x ≤ 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hstep
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  by_contra! h
  obtain ⟨y, hy, hRy⟩ := hsmall (F x) h (2 * x)
  obtain ⟨n, hlo, hhi⟩ := exists_dyadic_band hx0 hy
  have aux (k : ℕ) : x ≤ (2 : ℝ) ^ k * x ∧ F x ≤ F ((2 : ℝ) ^ k * x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      refine ⟨by linarith only [hx0, ih.1], ih.2.trans ?_⟩
      exact (hT _ (hx.trans ih.1)).2 _ le_rfl (by linarith only [hx0, ih.1])
  have lower := (aux n).2.trans ((hT _ (hx.trans (aux n).1)).2 y hlo hhi)
  have hyT : T ≤ y := by linarith only [hx, hx0, hy]
  exact (not_lt.mpr (lower.trans (hT y hyT).1)) hRy

/-- A09 from arbitrarily late small upper values and one-sided band differences. -/
theorem eventually_of_band {R : ℝ → ℝ} {C ε : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) (hC : 0 ≤ C)
    (hsmall : ∀ t : ℝ, 0 < t → ∀ A : ℝ, ∃ y ≥ A, R y < t)
    (hstep : ∀ᶠ x in atTop, ∀ y : ℝ, 2 * x ≤ y → y ≤ 4 * x →
      R x - R y ≤ C * x ^ (4 * ε + (2 : ℝ)⁻¹ - 1)) :
    ∀ᶠ x in atTop, R x ≤ x ^ (8 * ε + (2 : ℝ)⁻¹ - 1) := by
  let a := 4 * ε + (2 : ℝ)⁻¹ - 1
  have ha : a < 0 := by dsimp [a]; linarith [h.2]
  have hden : 0 < 1 - (2 : ℝ) ^ a := by
    apply sub_pos.mpr
    simpa only [Real.rpow_zero] using
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ha)
  let K := C / (1 - (2 : ℝ) ^ a)
  have hK : 0 ≤ K := div_nonneg hC hden.le
  have hKC : K * (1 - (2 : ℝ) ^ a) = C := div_mul_cancel₀ _ hden.ne'
  have bound : ∀ᶠ x in atTop, R x - K * x ^ a ≤ 0 := by
    apply eventually_nonpos_of_band (F := fun x => R x - K * x ^ a) hsmall
    filter_upwards [hstep, eventually_gt_atTop (0 : ℝ)] with x hs hx
    refine ⟨sub_le_self _ (mul_nonneg hK (Real.rpow_nonneg hx.le _)), ?_⟩
    intro y hlo hhi
    have hs' : R x - R y ≤ C * x ^ a := hs y hlo hhi
    have hry : y ^ a ≤ (2 : ℝ) ^ a * x ^ a := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo ha.le
    change R x - K * x ^ a ≤ R y - K * y ^ a
    calc
      _ ≤ R y + C * x ^ a - K * x ^ a := by linarith only [hs']
      _ = R y - K * (2 ^ a * x ^ a) := by rw [← hKC]; ring
      _ ≤ R y - K * y ^ a := sub_le_sub_left (mul_le_mul_of_nonneg_left hry hK) _
  have hgrow : Tendsto (fun x : ℝ => x ^ (4 * ε)) atTop atTop :=
    tendsto_rpow_atTop (by linarith [h.1] : 0 < 4 * ε)
  filter_upwards [bound, hgrow.eventually (eventually_ge_atTop K),
    eventually_gt_atTop (0 : ℝ)] with x hb hk hx
  calc
    R x ≤ K * x ^ a := sub_nonpos.mp hb
    _ ≤ x ^ (4 * ε) * x ^ a := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hx.le _)
    _ = x ^ (8 * ε + (2 : ℝ)⁻¹ - 1) := by
      rw [← Real.rpow_add hx, show 4 * ε + a = 8 * ε + (2 : ℝ)⁻¹ - 1 by dsimp [a]; ring]

end RHRed.AHVRQuick
