import Spine.ScaleKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! On every fixed interval below π, the scaled negative derivatives
of the polynomial kernels eventually increase with the argument. -/

namespace SteklovOdd

open Filter Set

noncomputable def scaleSlope (N : ℕ) (s : ℝ) : ℝ :=
  s * (1 - Real.cos s ^ (2 * N)) / Real.sin s

theorem scaleSlope_eq_deriv (N : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    scaleSlope N s = -s * deriv (scaleKernel N) s := by
  rw [scaleSlope, (hasDerivAt_scaleKernel N hs).deriv]
  ring

private noncomputable def slopeNumerator (N : ℕ) (s : ℝ) : ℝ :=
  (1 - (Real.cos s ^ 2) ^ N) * (Real.sin s - s * Real.cos s) +
    s * Real.cos s * (2 * (N : ℝ) * (Real.cos s ^ 2) ^ (N - 1) * Real.sin s ^ 2)

private theorem hasDerivAt_scaleSlope (N : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    HasDerivAt (scaleSlope N) (slopeNumerator N s / Real.sin s ^ 2) s := by
  have hq : HasDerivAt (fun x => Real.cos x ^ 2) (2 * Real.cos s * -Real.sin s) s := by
    simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      using! (Real.hasDerivAt_cos s).pow 2
  have hpow : HasDerivAt (fun x => 1 - (Real.cos x ^ 2) ^ N)
      (-((N : ℝ) * (Real.cos s ^ 2) ^ (N - 1) * (2 * Real.cos s * -Real.sin s))) s :=
    (hq.pow N).const_sub 1
  have hf : scaleSlope N = fun x => x * (1 - (Real.cos x ^ 2) ^ N) / Real.sin x := by
    funext x
    rw [scaleSlope, pow_mul]
  have hd : slopeNumerator N s =
      (1 * (1 - (Real.cos s ^ 2) ^ N) +
        s * (-((N : ℝ) * (Real.cos s ^ 2) ^ (N - 1) * (2 * Real.cos s * -Real.sin s)))) *
        Real.sin s - s * (1 - (Real.cos s ^ 2) ^ N) * Real.cos s := by
    unfold slopeNumerator
    ring
  rw [hf, hd]
  exact ((hasDerivAt_id' s).mul hpow).div (Real.hasDerivAt_sin s)
    (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'

private theorem sine_minus_mul_cos_nonneg {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    0 ≤ Real.sin s - s * Real.cos s := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hs.1
    Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hx.1.le hs.2.le hx.2.le
  rw [he, Real.sin_zero, sub_zero, sub_zero, le_div_iff₀ hs.1, mul_comm] at h
  exact sub_nonneg.mpr h

private theorem eventually_scale_bound {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) * c ^ (N - 1) + c ^ N ≤ 1 := by
  have hlim := tendsto_self_mul_const_pow_of_lt_one hc.le hu
  have hpos : 0 < (1 - c) * c / 2 := half_pos (mul_pos (sub_pos.mpr hu) hc)
  filter_upwards [(tendsto_order.mp hlim).2 _ hpos, eventually_ge_atTop (1 : ℕ)] with N hN hn
  have hpow : c ^ N ≤ c := by
    simpa only [pow_one] using pow_le_pow_of_le_one hc.le hu.le hn
  have hm : 2 * (N : ℝ) * c ^ (N - 1) ≤ 1 - c := by
    apply le_of_mul_le_mul_right _ hc
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    linarith only [hN]
  linarith only [hm, hpow]

private theorem slopeNumerator_nonneg {b c s : ℝ} {N : ℕ}
    (hb : b < Real.pi) (hs : s ∈ Ioo 0 b) (hc : Real.cos b ^ 2 ≤ c)
    (hN : 2 * (N : ℝ) * c ^ (N - 1) + c ^ N ≤ 1) : 0 ≤ slopeNumerator N s := by
  have hs' : s ∈ Ioo 0 Real.pi := ⟨hs.1, hs.2.trans hb⟩
  have hq := sq_nonneg (Real.cos s)
  have hq₁ : Real.cos s ^ 2 ≤ 1 := by
    linarith only [Real.sin_sq_add_cos_sq s, sq_nonneg (Real.sin s)]
  have hmain := sub_nonneg.mpr (pow_le_one₀ hq hq₁ (n := N))
  have hn : 0 ≤ 2 * (N : ℝ) := mul_nonneg zero_lt_two.le (Nat.cast_nonneg _)
  unfold slopeNumerator
  rcases le_total 0 (Real.cos s) with hp | hp
  · exact add_nonneg (mul_nonneg hmain (sine_minus_mul_cos_nonneg hs'))
      (mul_nonneg (mul_nonneg hs.1.le hp)
        (mul_nonneg (mul_nonneg hn (pow_nonneg hq _)) (sq_nonneg _)))
  have hqb : Real.cos s ^ 2 ≤ c := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hs.1.le hb.le hs.2.le
    have h₂ := pow_le_pow_left₀ (neg_nonneg.mpr hp) (neg_le_neg h) 2
    rw [neg_sq, neg_sq] at h₂
    exact h₂.trans hc
  have hsin : Real.sin s ^ 2 ≤ 1 := by linarith only [Real.sin_sq_add_cos_sq s, hq]
  have hterm : 2 * (N : ℝ) * (Real.cos s ^ 2) ^ (N - 1) * Real.sin s ^ 2 ≤
      1 - (Real.cos s ^ 2) ^ N := by
    have he := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqb (N - 1)) hn)
      hsin (sq_nonneg _) (mul_nonneg hn (pow_nonneg (hq.trans hqb) _))
    rw [mul_one] at he
    linarith only [he, hN, pow_le_pow_left₀ hq hqb N]
  calc
    0 ≤ (1 - (Real.cos s ^ 2) ^ N) * Real.sin s :=
      mul_nonneg hmain (Real.sin_pos_of_pos_of_lt_pi hs'.1 hs'.2).le
    _ = (1 - (Real.cos s ^ 2) ^ N) * (Real.sin s - s * Real.cos s) +
        s * Real.cos s * (1 - (Real.cos s ^ 2) ^ N) := by ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonpos_left hterm (mul_nonpos_of_nonneg_of_nonpos hs.1.le hp))

theorem eventually_monotoneOn_scaleSlope {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) :
    ∀ᶠ N : ℕ in atTop, MonotoneOn (scaleSlope N) (Ioo 0 b) := by
  have hq : Real.cos b ^ 2 < 1 := by
    linarith only [Real.sin_sq_add_cos_sq b,
      pow_pos (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2) 2]
  let c := (1 + Real.cos b ^ 2) / 2
  have hc : 0 < c := by unfold c; linarith only [sq_nonneg (Real.cos b)]
  have hu : c < 1 := by unfold c; linarith only [hq]
  have hl : Real.cos b ^ 2 ≤ c := by unfold c; linarith only [hq]
  filter_upwards [eventually_scale_bound hc hu] with N hN
  have hd (s : ℝ) (hs : s ∈ Ioo 0 b) :
      HasDerivAt (scaleSlope N) (slopeNumerator N s / Real.sin s ^ 2) s :=
    hasDerivAt_scaleSlope N ⟨hs.1, hs.2.trans hb.2⟩
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun s => slopeNumerator N s / Real.sin s ^ 2) (convex_Ioo _ _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  exact div_nonneg (slopeNumerator_nonneg hb.2 (interior_subset hs) hl hN) (sq_nonneg _)

end SteklovOdd
