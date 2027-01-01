-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Finite
public import Mathlib.Analysis.SpecificLimits.Basic

/-! From the finite estimate to natural density one,
without any rate assumption on the threshold. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open Filter Topology
open scoped Classical

noncomputable def proportion (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ((#{x ∈ range N | P x}) : ℝ) / N

theorem by_landing {P : ℕ → Prop}
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℕ in atTop,
      Lands x (2 ^ (312 * j)) (radiusAt (2 ^ j) x) → P x) :
    Tendsto (proportion P) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hg : Tendsto (fun j : ℕ => (2 : ℝ) ^ 40 / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨j, hj, hp⟩ := (h.and (hg.eventually (gt_mem_nhds
    (show (0 : ℝ) < ε / 2 by positivity)))).exists
  change (2 : ℝ) ^ 40 / 2 ^ j < ε / 2 at hp
  obtain ⟨l, hl⟩ := eventually_atTop.1 hj
  have ht : Tendsto (fun n : ℕ => ((l + 1 : ℕ) : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)),
    eventually_gt_atTop (0 : ℕ)] with N hs hn
  let G := (range N).filter P
  let R := (range N).filter fun x => 0 < x ∧ ¬Lands x (2 ^ (312 * j)) (radiusAt (2 ^ j) x)
  have hsub : range N ⊆ (G ∪ R) ∪ range (l + 1) := by
    intro x hx
    by_cases hw : x < l + 1
    · exact mem_union_right _ (mem_range.mpr hw)
    refine mem_union_left _ ?_
    by_cases hc : P x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hc⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx, by omega, fun v => hc (hl x (by omega) v)⟩)
  have card : N ≤ G.card + R.card + (l + 1) := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range, card_range] at h1
    have h2 := card_union_le G R
    omega
  have card' : (N : ℝ) ≤ (G.card : ℝ) + R.card + ((l + 1 : ℕ) : ℝ) := by exact_mod_cast card
  have hgu : (G.card : ℝ) ≤ N := by
    exact_mod_cast (card_le_card (filter_subset P (range N))).trans_eq (card_range _)
  have hc : (2 : ℝ) ^ j * R.card ≤ 2 ^ 40 * (N : ℝ) := by exact_mod_cast controlled_finite j N
  have hr : (R.card : ℝ) / N < ε / 2 := by
    refine lt_of_le_of_lt ?_ hp
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (R.card : ℝ)]
    exact hc
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  change ((l + 1 : ℕ) : ℝ) / N < ε / 2 at hs
  rw [Real.dist_eq]
  change |(G.card : ℝ) / N - 1| < ε
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hn', div_lt_iff₀ hn']
  constructor <;> linarith only [card', hgu, (div_lt_iff₀ hn').mp hr,
    (div_lt_iff₀ hn').mp hs, mul_pos he hn']

theorem radius_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℕ in atTop, radiusAt (2 ^ j) x ≤ ε * Real.log x := by
  have hr : Tendsto (fun j : ℕ => Nat.sqrt (2 ^ j)) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
      (eventually_ge_atTop (n * n))] with j hj
    exact Nat.le_sqrt.mpr hj
  have hw : Tendsto (fun j : ℕ => (64 : ℝ) / Nat.sqrt (2 ^ j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hr)
  filter_upwards [hw.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with j hj
  have hn : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let C := (2 : ℝ) ^ 23 * ((2 ^ j : ℕ) : ℝ) ^ 2
  filter_upwards [hn.eventually (eventually_ge_atTop (C / (ε / 2)))] with x hx
  change (64 : ℝ) / Nat.sqrt (2 ^ j) < ε / 2 at hj
  have ht := mul_le_mul_of_nonneg_right hj.le (Real.log_natCast_nonneg x)
  have hc := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp (show C / (ε / 2) ≤ Real.log x from hx)
  change 64 * (Real.log x / Nat.sqrt (2 ^ j)) + C ≤ _
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [hc, ht]

end CollatzLocal.Power
end
