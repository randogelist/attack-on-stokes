import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Weighted
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Rate

/-!
The real part of the top line of (102.3) suffices. The input supplies a
remainder estimate, with the sign on the leading contribution fixed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

variable {P : ℕ → ℝ} {β δ : ℝ}

/-- The real inverse-transform estimate at a strict gap δ < β. -/
structure Leading (P : ℕ → ℝ) (δ β : ℝ) where
  b : ℕ
  mass : Fin b → ℝ
  angle : Fin b → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  positive : 0 < ∑ i, mass i
  error : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    |P n + Real.exp (β * (n : ℝ)) * wave mass angle n| ≤ C * Real.exp (δ * (n : ℝ))

theorem exp_grows {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => Real.exp (r * (n : ℝ))) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)

/-- Absorb any fixed constant in the gap between two exponentials. -/
theorem absorb {C c : ℝ} (hc : 0 < c) (h : δ < β) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (δ * (n : ℝ)) ≤ c * Real.exp (β * (n : ℝ)) := by
  filter_upwards [(exp_grows (sub_pos.mpr h)).eventually_ge_atTop (C / c)] with n hn
  have he := (div_le_iff₀ hc).mp hn
  rw [sub_mul, Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)] at he
  exact he.trans_eq (mul_comm _ _)

namespace Leading

variable (D : Leading P δ β)

theorem wave_abs (n : ℕ) : |wave D.mass D.angle n| ≤ ∑ i, D.mass i := by
  unfold wave
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (D.nonneg i)]
  exact mul_le_of_le_one_right (D.nonneg i) (Real.abs_cos_le_one _)

include D in
theorem high (h : δ < β) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |P n| ≤ Real.exp ((β+ε) * (n : ℝ)) := by
  obtain ⟨C, hC, hE⟩ := D.error
  filter_upwards [hE, (exp_grows he).eventually_ge_atTop (C + ∑ i, D.mass i)] with n hn hg
  have hr := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg n))) hC
  have hw := mul_le_mul_of_nonneg_left (D.wave_abs n) (Real.exp_pos (β * (n : ℝ))).le
  have hu := mul_le_mul_of_nonneg_left hg (Real.exp_pos (β * (n : ℝ))).le
  rw [add_mul, Real.exp_add]
  have hx := abs_sub (P n + Real.exp (β * (n : ℝ)) * wave D.mass D.angle n)
    (Real.exp (β * (n : ℝ)) * wave D.mass D.angle n)
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (Real.exp_pos _)] at hx
  linarith only [hx, hn, hr, hw, hu]

theorem low (h : δ < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * D.b ∧
      P (k*n) ≤ -(c * Real.exp (β * ((k * n : ℕ) : ℝ))) := by
  obtain ⟨C, _, hE⟩ := D.error
  let c := margin D.mass / 2
  have hc : 0 < c := half_pos (margin_pos _ D.positive)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hE.and (absorb (C := C) hc h))
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn
  obtain ⟨k, hk, hkb, hw⟩ := weighted_hit D.mass D.angle D.nonneg D.positive n
  have hkn : n ≤ k*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hk
  obtain ⟨h₁, h₂⟩ := hM (k*n) (hn.trans hkn)
  have he := (le_abs_self _).trans (h₁.trans h₂)
  have hp := mul_le_mul_of_nonneg_left hw.le (Real.exp_pos (β * ((k*n : ℕ) : ℝ))).le
  refine ⟨k, hk, hkb, ?_⟩
  unfold c at he ⊢
  linarith only [he, hp]

theorem fixed_rate (h : δ < β) (hb : 0 ≤ β) {N J : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hJ : ∀ᶠ l in atTop, 4 * D.b ≤ J l) :
    Tendsto (fun l => blockScore P (N l) (J l)) atTop (𝓝 β) :=
  blockScore_tendsto_fixed hb (D.high h) (fun _ => D.low h) hN hJ

/-- This conclusion directly contradicts a uniform floor on any cofinal
subsequence, even if the full sequence of widths does not tend to infinity. -/
theorem escape (h : δ < β) (hb : 0 < β) {N J : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hJ : ∀ᶠ l in atTop, 4 * D.b ≤ J l) (B : ℝ) :
    ∀ᶠ l in atTop, ∃ k : ℕ, 1 ≤ k ∧ k ≤ J l ∧ P (k*N l) < B := by
  obtain ⟨c,hc,hit⟩ := D.low h
  have hdiv := ((exp_grows hb).const_mul_atTop hc).comp hN
  filter_upwards [hN.eventually hit, hJ, hdiv.eventually_gt_atTop (-B)] with l hl hj hm
  obtain ⟨k,hk,hkb,hp⟩ := hl
  have hkn : N l ≤ k * N l := by simpa only [one_mul] using Nat.mul_le_mul_right (N l) hk
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkn : (N l : ℝ) ≤ ((k*N l : ℕ) : ℝ))
      hb.le)) hc.le
  change -B < c * Real.exp (β * (N l : ℝ)) at hm
  exact ⟨k,hk,hkb.trans hj, hp.trans_lt (by linarith only [he,hm])⟩

end Leading

#print axioms Leading.low
#print axioms Leading.fixed_rate
#print axioms Leading.escape

end Secondgen.Admission.OddURH.RadialHeat

end
