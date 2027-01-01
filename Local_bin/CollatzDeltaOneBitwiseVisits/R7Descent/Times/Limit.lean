-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Times.Tail

/-! A limit argument with a fixed error parameter before the starting value tends to infinity. -/

@[expose] public section
namespace CollatzLocal.Pace
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open Filter Topology

open Classical in
theorem enough {P : ℕ → Prop} (Q : ℕ → ℕ → Prop)
    (hz : ∀ j N : ℕ, 2 ^ j * #{x ∈ range N | 0 < x ∧ ¬Q j x} ≤ 2 ^ 40 * N)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ x : ℕ in atTop, Q j x → P x) :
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
  let R := (range N).filter fun x => 0 < x ∧ ¬Q j x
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
  have hc : (2 : ℝ) ^ j * R.card ≤ 2 ^ 40 * (N : ℝ) := by exact_mod_cast hz j N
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

def Regular (ε : ℝ) (x : ℕ) : Prop := 1 < x ∧ (Settles x → Arrives x (ε * Real.log x))

def Clear (j x : ℕ) : Prop := ¬Stranded (2 ^ (312 * j)) (2 ^ j) x

open Classical in
theorem regular {ε : ℝ} (he : 0 < ε) : Tendsto (proportion (Regular ε)) atTop (𝓝 1) := by
  apply enough Clear
  · intro j N
    apply exceptional (j := j) rfl
    intro x hx
    refine ⟨mem_range.mp (mem_filter.mp hx).1, of_not_not ?_⟩
    exact (mem_filter.mp hx).2.2
  filter_upwards [radius_small (show 0 < ε / 2 by positivity),
    eventually_ge_atTop (40 : ℕ)] with j hj hb
  obtain ⟨M, hm⟩ := finite_tail (2 ^ (312 * j))
  have ht : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hj, eventually_gt_atTop (1 : ℕ),
    ht.eventually (eventually_ge_atTop (4 * (M : ℝ) / (ε / 2)))] with x hu hx hw
  intro h
  refine ⟨hx, ?_⟩
  have pos : 0 < x := by omega
  intro hs
  have hp : 2 ^ 40 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hb
  obtain ⟨t, hf⟩ := first_hit hs
  have ht' := first_path (j := j) (by omega) hp pos h
  have ha := to_first hm pos hf ht' t le_rfl
  have hc := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp
    (show 4 * (M : ℝ) / (ε / 2) ≤ Real.log x from hw)
  rw [show ε * Real.log x = 2 * (ε * Real.log x / 2) by ring]
  apply by_both pos hf
  apply ha.loosen
  unfold tolerance
  unfold radiusAt at hu
  linarith only [hu, hc, sq_nonneg (((2 ^ j : ℕ)) : ℝ)]

end CollatzLocal.Pace
end
