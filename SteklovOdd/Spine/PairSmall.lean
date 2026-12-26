import Spine.PairFold

/-! A bound on the oscillation of the first two cosines permits a
constant threshold at small mass fractions for every second coefficient. -/

namespace SteklovOdd

open Set

theorem pair_oscillation (b x y : ℝ) :
    (pairWave 1 b x - pairWave 1 b y)^2 ≤ 4 * (1 + 2*b^2) := by
  let z := Real.cos x
  let w := Real.cos y
  let s := |z+w|
  have hz := abs_le.mp (Real.abs_cos_le_one x)
  have hw := abs_le.mp (Real.abs_cos_le_one y)
  have hs : |z-w| + s ≤ 2 := by
    unfold s z w
    apply le_sub_iff_add_le.mp
    apply abs_le.mpr
    constructor
    · rw [neg_sub, sub_le_iff_le_add]
      exact abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hw.2]⟩
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      exact abs_le.mpr ⟨by linarith only [hw.1], by linarith only [hz.2]⟩
  have hr : |z-w| ≤ 2-s := le_sub_iff_add_le.mpr hs
  have hh : (2-s)^2 * (1+2*s^2) ≤ 4 := by
    have hu := (abs_nonneg _).trans hr
    have hp : 0 ≤ s := abs_nonneg _
    linarith only [sq_nonneg s, mul_nonneg (mul_nonneg hp hu) (sq_nonneg (1-s))]
  have hc : (1+2*b*(z+w))^2 ≤ (1+2*b^2)*(1+2*s^2) := by
    unfold s
    rw [sq_abs]
    linarith only [sq_nonneg (b - (z+w))]
  have hb : 0 ≤ 1 + 2*b^2 := by linarith only [sq_nonneg b]
  have he : pairWave 1 b x - pairWave 1 b y = (z-w)*(1+2*b*(z+w)) := by
    unfold pairWave z w
    rw [Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hd := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hd
  rw [he, mul_pow]
  calc
    _ ≤ (2-s)^2 * ((1+2*b^2)*(1+2*s^2)) := mul_le_mul hd hc (sq_nonneg _) (sq_nonneg _)
    _ = (2-s)^2 * (1+2*s^2) * (1+2*b^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hb

theorem pair_center (b : ℝ) :
    ∃ d : ℝ, ∀ x ∈ Icc (0 : ℝ) Real.pi, (pairWave 1 b x - d)^2 ≤ 1 + 2*b^2 := by
  have hc := (continuous_pairWave 1 b).continuousOn (s := Icc (0 : ℝ) Real.pi)
  have hn := Set.nonempty_Icc.mpr Real.pi_pos.le
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn hn hc
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMinOn hn hc
  refine ⟨(pairWave 1 b x + pairWave 1 b y)/2, ?_⟩
  intro u hu
  have hl : pairWave 1 b y ≤ pairWave 1 b u := hy hu
  have hh : pairWave 1 b u ≤ pairWave 1 b x := hx hu
  linarith only [pair_oscillation b x y, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

theorem pair_small (t b : ℝ) (hr : 2*t ≤ oddCosRecip t) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (pairWave 1 b) t d q ≤ oddCosRecip t * (Real.pi / 2 * (1 + 2*b^2)) := by
  obtain ⟨d,hd⟩ := pair_center b
  let B := 1 + 2*b^2
  have hb : 0 ≤ B := by unfold B; linarith only [sq_nonneg b]
  refine ⟨d, B, hb, ?_⟩
  have hz : (∫ x in (0 : ℝ)..Real.pi, max ((pairWave 1 b x - d)^2 - B) 0) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le Real.pi_pos.le] at hx
        exact max_eq_right (sub_nonpos.mpr (hd x hx))
      _ = 0 := by simp
  rw [excessCost, hz, add_zero]
  exact (show B * (Real.pi*t) = 2*t * (Real.pi/2 * B) by ring).le.trans
    (mul_le_mul_of_nonneg_right hr (mul_nonneg Real.pi_div_two_pos.le hb))

end SteklovOdd
