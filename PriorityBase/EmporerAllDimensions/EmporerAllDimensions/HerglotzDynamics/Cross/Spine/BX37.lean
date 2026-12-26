import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Denumerable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Limit passage in BX37. The frequency and physical shell estimates are
explicit inputs. The start of the averaging interval may depend on its length. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross

open Filter Finset Topology

def heatMean (start : ℕ → ℕ) (u : ℕ → ℝ) (L : ℕ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i ∈ range L, u (start L + i)

def heatMask (rank : ℕ → ℕ) (n N l : ℕ) : ℝ :=
  if rank l = n ∧ N ≤ l then 1 else 0

def HeatFrequencies (rank start : ℕ → ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ n N, Tendsto (heatMean start (heatMask rank n N)) atTop (𝓝 (μ n))

private theorem heat_minorant (rank start : ℕ → ℕ) (μ u v : ℕ → ℝ) (T : ℝ)
    (hμ : ∀ n, 0 ≤ μ n) (hmass : HasSum μ 1)
    (hf : HeatFrequencies rank start μ)
    (hu : ∀ l, 0 ≤ u l)
    (hs : HasSum (fun n => μ n * v n) T)
    (hloc : ∀ n, ∀ η : ℝ, 0 < η →
      ∀ᶠ l in atTop, rank l = n → v n - η ≤ u l)
    {a : ℝ} (ha : a < T) :
    ∀ᶠ L in atTop, a < heatMean start u L := by
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hs.tendsto_sum_nat).1 a ha).exists
  let η := ((∑ n ∈ range R, μ n * v n) - a) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hR)
  have he : ∀ n, ∃ N, ∀ l ≥ N, rank l = n → v n - η ≤ u l :=
    fun n => eventually_atTop.1 (hloc n η hη)
  choose N hN using he
  have hsum : ∑ n ∈ range R, μ n ≤ 1 := by
    have hh := hmass.summable.sum_le_tsum (range R) (fun n _ => hμ n)
    rwa [hmass.tsum_eq] at hh
  have hlt : a < ∑ n ∈ range R, μ n * (v n - η) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    have hmul := mul_le_mul_of_nonneg_right hsum hη.le
    have hid : η + η = (∑ n ∈ range R, μ n * v n) - a :=
      add_halves _
    linarith
  have hlim : ∀ M : ℕ, Tendsto (fun L => ∑ n ∈ range M,
      heatMean start (heatMask rank n (N n)) L * (v n - η))
      atTop (𝓝 (∑ n ∈ range M, μ n * (v n - η))) := by
    intro M
    induction M with
    | zero => simpa only [range_zero, sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | succ M ih =>
      simp only [sum_range_succ]
      exact ih.add ((hf M (N M)).mul_const (v M - η))
  have hpoint : ∀ l, (∑ n ∈ range R,
      heatMask rank n (N n) l * (v n - η)) ≤ u l := by
    intro l
    by_cases hk : rank l ∈ range R
    · rw [sum_eq_single_of_mem (rank l) hk]
      · by_cases hle : N (rank l) ≤ l
        · simpa [heatMask, hle] using hN (rank l) l hle rfl
        · simpa [heatMask, hle] using hu l
      · intro n _ hn
        simp [heatMask, Ne.symm hn]
    · rw [sum_eq_zero]
      · exact hu l
      · intro n hn
        have hne : rank l ≠ n := fun h => hk (h.symm ▸ hn)
        simp [heatMask, hne]
  filter_upwards [(tendsto_order.1 (hlim R)).1 _ hlt] with L hL
  refine lt_of_lt_of_le hL ?_
  calc
    _ = (L : ℝ)⁻¹ * ∑ n ∈ range R, ∑ i ∈ range L,
        heatMask rank n (N n) (start L + i) * (v n - η) := by
      simp only [heatMean, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ heatMean start u L := by
      unfold heatMean
      rw [Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hpoint (start L + i)))
        (by positivity)

/-- Each rank may have its own stabilization time. Applying the same
lower estimate to the complementary observable yields the upper limit. -/
theorem heat_transfer (rank start : ℕ → ℕ) (μ u v : ℕ → ℝ) (C T : ℝ)
    (hμ : ∀ n, 0 ≤ μ n) (hmass : HasSum μ 1)
    (hf : HeatFrequencies rank start μ)
    (hu : ∀ l, 0 ≤ u l ∧ u l ≤ C)
    (hs : HasSum (fun n => μ n * v n) T)
    (hloc : ∀ n, ∀ η : ℝ, 0 < η → ∀ᶠ l in atTop, rank l = n →
      v n - η ≤ u l ∧ u l ≤ v n + η) :
    Tendsto (heatMean start u) atTop (𝓝 T) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    refine heat_minorant rank start μ u v T hμ hmass hf (fun l => (hu l).1)
      hs ?_ ha
    intro n η hη
    filter_upwards [hloc n η hη] with l hl
    exact fun h => (hl h).1
  · intro a ha
    have hs' : HasSum (fun n => μ n * (C - v n)) (C - T) := by
      simpa only [one_mul, mul_sub] using (hmass.mul_right C).sub hs
    have hlow : ∀ᶠ L in atTop, C - a < heatMean start (fun l => C - u l) L := by
      refine heat_minorant rank start μ (fun l => C - u l) (fun n => C - v n)
        (C - T) hμ hmass hf (fun l => sub_nonneg.mpr (hu l).2) hs' ?_
        (sub_lt_sub_left ha C)
      intro n η hη
      filter_upwards [hloc n η hη] with l hl
      intro heq
      linarith [(hl heq).2]
    filter_upwards [hlow, eventually_gt_atTop (0 : ℕ)] with L h hL
    have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hmean : heatMean start (fun l => C - u l) L = C - heatMean start u L := by
      simp only [heatMean, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hL', one_mul]
    rw [hmean] at h
    linarith

def heatCost (f g : ℕ → Bool) (n : ℕ) (z : Bool) : ℝ :=
  (if z then 1 else 0) + (if f n = g n then 0 else 2)

def heatMoving (rank : ℕ → ℕ) (b : ℕ → ℕ → Bool) (f g : ℕ → Bool) (l : ℕ) : ℝ :=
  heatCost f g (rank l)
    (b (Nat.unpair (rank l)).2 ((Nat.unpair (rank l)).1 + l + 1))

def heatStable (ε f g : ℕ → Bool) (n : ℕ) : ℝ :=
  heatCost f g n (ε (Nat.unpair n).2)

theorem heat_cost_bounds (f g : ℕ → Bool) (n : ℕ) (z : Bool) :
    0 ≤ heatCost f g n z ∧ heatCost f g n z ≤ 3 := by
  cases z <;> by_cases he : f n = g n <;> norm_num [heatCost, he]

theorem heat_moving_on_rank (rank : ℕ → ℕ) (b : ℕ → ℕ → Bool) (ε f g : ℕ → Bool)
    (hstab : ∀ j, ∀ᶠ N in atTop, b j N = ε j) (n : ℕ) :
    ∀ᶠ l in atTop, rank l = n → heatMoving rank b f g l = heatStable ε f g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hstab (Nat.unpair n).2)
  filter_upwards [eventually_ge_atTop N] with l hl
  intro hr
  have hle : N ≤ (Nat.unpair n).1 + l + 1 :=
    le_trans hl (Nat.le_succ_of_le (Nat.le_add_left _ _))
  unfold heatMoving heatStable
  rw [hr, hN _ hle]

/-- Equation (82) from the heat envelope (81) and the rank frequencies.
For (81), take error l = 3 q^(4^l). Only its vanishing after the
positive power is needed. -/
theorem heat_moment (rank start : ℕ → ℕ) (μ D error : ℕ → ℝ)
    (b : ℕ → ℕ → Bool) (ε f g : ℕ → Bool) (p : ℝ) (hp : 0 < p)
    (hμ : ∀ n, 0 ≤ μ n) (hmass : HasSum μ 1)
    (hf : HeatFrequencies rank start μ)
    (hstab : ∀ j, ∀ᶠ N in atTop, b j N = ε j)
    (hD : ∀ l, 0 ≤ D l ∧ D l ≤ 3)
    (herr : Tendsto (fun l => error l ^ p) atTop (𝓝 0))
    (hbound : ∀ᶠ l in atTop, heatMoving rank b f g l ≤ D l ∧
      D l ≤ max (heatMoving rank b f g l) (error l)) :
    Tendsto (heatMean start (fun l => D l ^ p)) atTop
      (𝓝 (∑' n, μ n * heatStable ε f g n ^ p)) := by
  have hv : ∀ n, 0 ≤ heatStable ε f g n ∧ heatStable ε f g n ≤ 3 :=
    fun n => heat_cost_bounds f g n (ε (Nat.unpair n).2)
  have hs : Summable (fun n => μ n * heatStable ε f g n ^ p) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hμ n) (Real.rpow_nonneg (hv n).1 _)) ?_
      (hmass.summable.mul_right ((3 : ℝ) ^ p))
    intro n
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hv n).1 (hv n).2 hp.le) (hμ n)
  refine heat_transfer rank start μ (fun l => D l ^ p)
    (fun n => heatStable ε f g n ^ p) ((3 : ℝ) ^ p) _ hμ hmass hf ?_ hs.hasSum ?_
  · intro l
    exact ⟨Real.rpow_nonneg (hD l).1 _, Real.rpow_le_rpow (hD l).1 (hD l).2 hp.le⟩
  · intro n η hη
    filter_upwards [hbound, heat_moving_on_rank rank b ε f g hstab n,
      (tendsto_order.1 herr).2 _ hη] with l hl he he'
    intro hr
    rw [he hr] at hl
    have hlo := Real.rpow_le_rpow (hv n).1 hl.1 hp.le
    refine ⟨(sub_le_self _ hη.le).trans hlo, ?_⟩
    rcases le_max_iff.mp hl.2 with hc | hc
    · exact (Real.rpow_le_rpow (hD l).1 hc hp.le).trans (le_add_of_nonneg_right hη.le)
    · exact (Real.rpow_le_rpow (hD l).1 hc hp.le).trans
        (he'.le.trans (le_add_of_nonneg_left (Real.rpow_nonneg (hv n).1 _)))

#print axioms heat_moment

end EmporerAllDimensions.HerglotzDynamics.Cross
end
