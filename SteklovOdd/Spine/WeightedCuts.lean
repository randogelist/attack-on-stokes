import Spine.Moments
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Inverting the weighted angular coordinate for the moving sectors. -/

namespace SteklovOdd

open MeasureTheory

/-- A periodic weight with a uniform positive lower bound gives continuous
strictly ordered cuts. One period in weight coordinates advances the cut by T.
No continuity of the weight is needed. -/
theorem exists_weighted_cuts {w : ℝ → ℝ} {d T Q : ℝ}
    (hd : 0 < d) (hw : ∀ x, d ≤ w x)
    (hi : ∀ a b, IntervalIntegrable w volume a b)
    (hp : Function.Periodic w T) (ht : (∫ x in (0 : ℝ)..T, w x) = Q) :
    ∃ X : ℝ → ℝ, Continuous X ∧ StrictMono X ∧ X 0 = 0 ∧
      (∀ z, X (z + Q) = X z + T) ∧
      ∀ z q : ℝ, (∫ x in X z..X (z + q), w x) = q := by
  let A : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, w x
  have hc : Continuous A := intervalIntegral.continuous_primitive hi 0
  have h0 : A 0 = 0 := intervalIntegral.integral_same
  have hadd (a b : ℝ) : A a + (∫ x in a..b, w x) = A b :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
  have hlo (a b : ℝ) (hab : a ≤ b) : (b - a) * d ≤ A b - A a := by
    have h := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := d)) (hi a b) (fun x _ => hw x)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith only [h, hadd a b]
  have hm : StrictMono A := by
    intro a b hab
    exact sub_pos.mp ((mul_pos (sub_pos.mpr hab) hd).trans_le (hlo a b hab.le))
  have hs : Function.Surjective A := by
    intro y
    have he : y / d * d = y := div_mul_cancel₀ _ hd.ne'
    rcases le_total 0 y with hy | hy
    · have h := div_nonneg hy hd.le
      have hb := hlo 0 (y / d) h
      rw [sub_zero, he, h0, sub_zero] at hb
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc h hc.continuousOn
        (show y ∈ Set.Icc (A 0) (A (y / d)) from ⟨h0.le.trans hy, hb⟩)
      exact ⟨x, hx⟩
    · have h := div_nonpos_of_nonpos_of_nonneg hy hd.le
      have hb := hlo (y / d) 0 h
      rw [zero_sub, neg_mul, he, h0, zero_sub, neg_le_neg_iff] at hb
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc h hc.continuousOn
        (show y ∈ Set.Icc (A (y / d)) (A 0) from ⟨hb, hy.trans h0.ge⟩)
      exact ⟨x, hx⟩
  choose X hX using hs
  have hx : StrictMono X := by
    intro a b hab
    apply hm.lt_iff_lt.mp
    rwa [hX, hX]
  have hsurj : Function.Surjective X := fun t => ⟨A t, hm.injective (hX (A t))⟩
  refine ⟨X, hx.monotone.continuous_of_surjective hsurj, hx,
    hm.injective ((hX 0).trans h0.symm), ?_, ?_⟩
  · intro z
    apply hm.injective
    rw [hX, ← hadd (X z) (X z + T), hX, hp.intervalIntegral_add_eq (X z) 0,
      zero_add, ht]
  · intro z q
    have h := hadd (X z) (X (z + q))
    rw [hX, hX] at h
    exact add_left_cancel h

/-- For the tangent weight d + sρ the total and local integrals depend only
on the interval length and the unweighted density integral. -/
theorem affine_weight_integral {ρ : ℝ → ℝ} {a b : ℝ}
    (hi : IntervalIntegrable ρ volume a b) (d s : ℝ) :
    (∫ x in a..b, d + s * ρ x) = (b - a) * d + s * ∫ x in a..b, ρ x := by
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul s),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]

/-- Any positive step in the inverse coordinate produces a positive width,
a fraction in the closed interval, and the exact affine cost. -/
theorem affine_cut_fraction {ρ : ℝ → ℝ} {a b d s q : ℝ}
    (hi : IntervalIntegrable ρ volume a b)
    (hr : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) (hab : a < b)
    (he : (∫ x in a..b, d + s * ρ x) = q) :
    (∫ x in a..b, ρ x) / (b - a) ∈ Set.Icc (0 : ℝ) 1 ∧
      (b - a) * (d + s * ((∫ x in a..b, ρ x) / (b - a))) = q := by
  have hw := sub_pos.mpr hab
  have h₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun x => (hr x).1)
  have h₁ := intervalIntegral.integral_mono_on hab.le hi
    (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => (hr x).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h₁
  refine ⟨⟨div_nonneg h₀ hw.le, (div_le_one hw).mpr h₁⟩, ?_⟩
  rw [affine_weight_integral hi] at he
  rw [mul_add, mul_left_comm (b - a) s, mul_div_cancel₀ _ hw.ne', he]

end SteklovOdd
