import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Lipschitz

namespace AttackOnStokes.Picard

open Filter
open scoped Topology NNReal

/-- The subunit power limit, derived from the unbounded positive inverse powers. -/
private theorem power_tendsto_zero (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : Nat => r ^ n) atTop (𝓝 0) := by
  rcases hr0.eq_or_lt with h | h
  · exact (tendsto_add_atTop_iff_nat 1).mp (by simp [_root_.pow_succ, ← h])
  · have hi : 1 < r⁻¹ := (one_lt_inv₀ h).2 hr1
    have hg : Tendsto (fun n : Nat => (r⁻¹) ^ n) atTop atTop :=
      tendsto_atTop_atTop_of_monotone' (pow_right_mono₀ hi.le)
        (not_bddAbove_iff.2 fun x => Set.exists_range_iff.2 (pow_unbounded_of_one_lt x hi))
    exact (tendsto_inv_atTop_zero.comp hg).congr fun n => by simp

/-- Picard iteration from any starting point converges to the unique fixed point.
Applying this theorem to a complete subtype keeps every iterate inside the domain. -/
theorem existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → X) (start : X) {k : ℝ≥0} (hk : k < 1) (lip : LipschitzWith k f) :
    ∃! x, f x = x := by
  let orbit : ℕ → X := Nat.rec start (fun _ x => f x)
  have step (n : ℕ) : orbit (n + 1) = f (orbit n) := rfl
  have hk' : (k : ℝ) < 1 := hk
  let B : ℝ := dist start (f start) / (1 - (k : ℝ))
  have hden : 0 < 1 - (k : ℝ) := sub_pos.mpr hk'
  have hB : 0 ≤ B := div_nonneg dist_nonneg hden.le
  have hbalance : dist start (f start) + (k : ℝ) * B = B := by
    have hprod : B * (1 - (k : ℝ)) = dist start (f start) :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    rw [mul_sub, mul_one] at hprod
    calc
      dist start (f start) + (k : ℝ) * B =
          (B - B * (k : ℝ)) + B * (k : ℝ) := by
        rw [← hprod, mul_comm (k : ℝ) B]
      _ = B := sub_add_cancel _ _
  -- A uniform bound from the first iterate; no infinite-series theorem is used.
  have hbounded (j : ℕ) : dist start (orbit j) ≤ B := by
    induction j with
    | zero => simpa [orbit] using hB
    | succ j ih =>
      calc
        dist start (orbit (j + 1)) ≤
            dist start (f start) + dist (f start) (f (orbit j)) := by
          rw [step j]
          exact dist_triangle _ _ _
        _ ≤ dist start (f start) + (k : ℝ) * dist start (orbit j) :=
          add_le_add le_rfl (lip.dist_le_mul start (orbit j))
        _ ≤ dist start (f start) + (k : ℝ) * B :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih k.coe_nonneg)
        _ = B := hbalance
  -- Apply the contraction n times to the same pair of orbit points.
  have htail (n j : ℕ) : dist (orbit n) (orbit (n + j)) ≤ (k : ℝ)^n * B := by
    induction n with
    | zero => simpa [orbit] using hbounded j
    | succ n ih =>
      have hidx : (n + 1) + j = (n + j) + 1 := by omega
      calc
        dist (orbit (n + 1)) (orbit ((n + 1) + j)) =
            dist (f (orbit n)) (f (orbit (n + j))) := by
          rw [hidx, step n, step (n + j)]
        _ ≤ (k : ℝ) * dist (orbit n) (orbit (n + j)) := lip.dist_le_mul _ _
        _ ≤ (k : ℝ) * ((k : ℝ)^n * B) := mul_le_mul_of_nonneg_left ih k.coe_nonneg
        _ = (k : ℝ)^(n + 1) * B := by rw [pow_succ]; ac_rfl
  have hlim : Tendsto (fun n : ℕ => (k : ℝ)^n * B) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
    simpa only [zero_mul] using (power_tendsto_zero (k : ℝ) k.coe_nonneg hk').mul hconst
  have hc : CauchySeq orbit := by
    refine cauchySeq_of_le_tendsto_0' (fun n : ℕ => (k : ℝ)^n * B) ?_ hlim
    intro n m hnm
    have hm : n + (m - n) = m := by omega
    simpa only [hm] using htail n (m - n)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hfx : f x = x := by
    have mapped : Tendsto (fun n => f (orbit n)) atTop (𝓝 (f x)) :=
      (lip.continuous.tendsto x).comp hx
    have shifted : Tendsto (fun n => orbit (n + 1)) atTop (𝓝 x) :=
      hx.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique mapped (by simpa only [step] using shifted)
  refine ⟨x, hfx, ?_⟩
  intro y hy
  apply dist_eq_zero.mp
  by_contra hne
  have pos := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  have bound := lip.dist_le_mul y x
  rw [hy, hfx] at bound
  exact (not_lt_of_ge bound) (mul_lt_of_lt_one_left pos hk)

end AttackOnStokes.Picard
