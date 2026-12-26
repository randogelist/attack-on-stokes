import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! BX38. Directed costs for the limiting block coefficients of (82) and (83).
The machine classes enter only through the closure properties of RankClasses.
The coefficients ε are arbitrary and need not be computable. -/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross

open Filter Topology
open scoped Classical

def rankTable (f : ℕ → Bool) (R n : ℕ) : Bool := if n < R then f n else false

def replicateRanks (f : ℕ → Bool) (n : ℕ) : Bool := f (Nat.unpair n).1

/-- The diagonal and column maps use the same pairing as the Herglotz shift. -/
structure RankClasses where
  P : Set (ℕ → Bool)
  N : Set (ℕ → Bool)
  subset : P ⊆ N
  tables : ∀ f R, rankTable f R ∈ P
  diagonal : ∀ f ∈ N, replicateRanks f ∈ N
  columns : ∀ g ∈ P, ∀ j : ℕ, (fun k => g (Nat.pair k j)) ∈ P

theorem RankClasses.pNonempty (A : RankClasses) : A.P.Nonempty :=
  ⟨_, A.tables (fun _ => false) 0⟩

theorem RankClasses.nNonempty (A : RankClasses) : A.N.Nonempty :=
  A.pNonempty.mono A.subset

def rankInf (A : RankClasses) (D : (ℕ → Bool) → (ℕ → Bool) → ℝ)
    (f : ℕ → Bool) : ℝ := sInf (D f '' A.P)

def rankValue (A : RankClasses) (D : (ℕ → Bool) → (ℕ → Bool) → ℝ) : ℝ :=
  sSup (rankInf A D '' A.N)

private theorem rankValue_of_constant (A : RankClasses)
    (D : (ℕ → Bool) → (ℕ → Bool) → ℝ) (v : ℝ)
    (h : ∀ f ∈ A.N, rankInf A D f = v) : rankValue A D = v := by
  obtain ⟨f, hf⟩ := A.nNonempty
  have hm : IsGreatest (rankInf A D '' A.N) v := by
    refine ⟨⟨f, hf, h f hf⟩, ?_⟩
    rintro y ⟨g, hg, rfl⟩
    exact (h g hg).le
  exact hm.csSup_eq

def badFlag (ε : ℕ → Bool) : ℝ := if ∃ j, ε j = true then 1 else 0

def rankBit (ε : ℕ → Bool) (n : ℕ) : ℝ :=
  if ε (Nat.unpair n).2 = true then 1 else 0

def rankLevel (ε f g : ℕ → Bool) (n : ℕ) : ℝ :=
  rankBit ε n + if f n = g n then 0 else 2

def uniformCost (ε f g : ℕ → Bool) : ℝ := sSup (Set.range (rankLevel ε f g))

def uniformProfile (A : RankClasses) (ε : ℕ → Bool) : ℝ := rankValue A (uniformCost ε)

theorem badFlag_eq_zero_iff (ε : ℕ → Bool) :
    badFlag ε = 0 ↔ ∀ j, ε j = false := by
  by_cases h : ∃ j, ε j = true
  · obtain ⟨j, hj⟩ := h
    have hex : ∃ k, ε k = true := ⟨j, hj⟩
    refine iff_of_false (by rw [badFlag, if_pos hex]; exact one_ne_zero) ?_
    intro hh
    have hf := hh j
    rw [hj] at hf
    contradiction
  · refine iff_of_true (by rw [badFlag, if_neg h]) ?_
    intro j
    cases he : ε j with
    | false => rfl
    | true => exact (h ⟨j, he⟩).elim

private theorem peakColumn (ε : ℕ → Bool) :
    ∃ j : ℕ, ∀ k : ℕ, rankBit ε (Nat.pair k j) = badFlag ε := by
  by_cases h : ∃ j, ε j = true
  · obtain ⟨j, hj⟩ := h
    refine ⟨j, fun k => ?_⟩
    have hex : ∃ i, ε i = true := ⟨j, hj⟩
    rw [badFlag, if_pos hex, rankBit, Nat.unpair_pair]
    simp [hj]
  · refine ⟨0, fun k => ?_⟩
    have hz : ε 0 ≠ true := fun he => h ⟨0, he⟩
    rw [badFlag, if_neg h, rankBit, Nat.unpair_pair]
    exact if_neg hz

private theorem rankBit_le (ε : ℕ → Bool) (n : ℕ) : rankBit ε n ≤ badFlag ε := by
  by_cases h : ε (Nat.unpair n).2 = true
  · have hex : ∃ j, ε j = true := ⟨_, h⟩
    rw [rankBit, if_pos h, badFlag, if_pos hex]
  · rw [rankBit, if_neg h, badFlag]
    split <;> norm_num

private theorem rankLevel_bounds (ε f g : ℕ → Bool) (n : ℕ) :
    0 ≤ rankLevel ε f g n ∧ rankLevel ε f g n ≤ 3 := by
  unfold rankLevel rankBit
  split <;> split <;> norm_num

private theorem rankLevel_upper (ε f g : ℕ → Bool) (n : ℕ) :
    rankLevel ε f g n ≤ badFlag ε + 2 := by
  unfold rankLevel
  apply add_le_add (rankBit_le ε n)
  split <;> norm_num

private theorem uniformCost_lower (ε f g : ℕ → Bool) (n : ℕ) :
    rankLevel ε f g n ≤ uniformCost ε f g := by
  have hb : BddAbove (Set.range (rankLevel ε f g)) := by
    refine ⟨3, ?_⟩
    rintro y ⟨m, rfl⟩
    exact (rankLevel_bounds ε f g m).2
  exact le_csSup hb ⟨n, rfl⟩

private theorem uniformCost_upper (ε f g : ℕ → Bool) :
    uniformCost ε f g ≤ badFlag ε + 2 := by
  refine csSup_le (Set.range_nonempty (rankLevel ε f g)) ?_
  rintro y ⟨n, rfl⟩
  exact rankLevel_upper ε f g n

private theorem uniformCost_base (ε f g : ℕ → Bool) :
    badFlag ε ≤ uniformCost ε f g := by
  obtain ⟨j, hj⟩ := peakColumn ε
  refine le_trans ?_ (uniformCost_lower ε f g (Nat.pair 0 j))
  rw [rankLevel, hj]
  apply le_add_of_nonneg_right
  split <;> norm_num

private theorem uniformCost_self (ε f : ℕ → Bool) : uniformCost ε f f ≤ badFlag ε := by
  refine csSup_le (Set.range_nonempty (rankLevel ε f f)) ?_
  rintro y ⟨n, rfl⟩
  rw [rankLevel, if_pos rfl, add_zero]
  exact rankBit_le ε n

private theorem rankInf_le_cost (A : RankClasses) (ε f g : ℕ → Bool) (hg : g ∈ A.P) :
    rankInf A (uniformCost ε) f ≤ uniformCost ε f g := by
  have hb : BddBelow (uniformCost ε f '' A.P) := by
    refine ⟨badFlag ε, ?_⟩
    rintro y ⟨w, _, rfl⟩
    exact uniformCost_base ε f w
  exact csInf_le hb ⟨g, hg, rfl⟩

/-- A single replicated hard language forces a mismatch in every column. -/
theorem replicated_uniformCost (A : RankClasses) (ε h g : ℕ → Bool)
    (hh : h ∉ A.P) (hg : g ∈ A.P) :
    uniformCost ε (replicateRanks h) g = badFlag ε + 2 := by
  refine le_antisymm (uniformCost_upper _ _ _) ?_
  obtain ⟨j, hj⟩ := peakColumn ε
  have hex : ∃ k, h k ≠ g (Nat.pair k j) := by
    by_contra hn
    have he : h = fun k => g (Nat.pair k j) := by
      funext k
      exact Classical.byContradiction fun hne => hn ⟨k, hne⟩
    apply hh
    rw [he]
    exact A.columns g hg j
  obtain ⟨k, hk⟩ := hex
  have hne : replicateRanks h (Nat.pair k j) ≠ g (Nat.pair k j) := by
    simpa only [replicateRanks, Nat.unpair_pair] using hk
  refine le_trans ?_ (uniformCost_lower ε (replicateRanks h) g (Nat.pair k j))
  rw [rankLevel, hj, if_neg hne]

/-- Equation (86), before subtraction of the finite-exponent limit. -/
theorem uniformProfile_eq (A : RankClasses) (ε : ℕ → Bool) :
    uniformProfile A ε = badFlag ε + (if A.P = A.N then 0 else 2) := by
  by_cases he : A.P = A.N
  · rw [if_pos he, add_zero]
    refine rankValue_of_constant A (uniformCost ε) _ ?_
    intro f hf
    have hp : f ∈ A.P := he.symm ▸ hf
    refine le_antisymm ((rankInf_le_cost A ε f f hp).trans (uniformCost_self ε f)) ?_
    refine le_csInf (A.pNonempty.image (uniformCost ε f)) ?_
    rintro y ⟨g, _, rfl⟩
    exact uniformCost_base ε f g
  · rw [if_neg he]
    have hex : ∃ h ∈ A.N, h ∉ A.P := by
      by_contra hn
      apply he
      apply Set.Subset.antisymm A.subset
      intro h hh
      exact Classical.byContradiction fun hp => hn ⟨h, hh, hp⟩
    obtain ⟨h, hh, hnp⟩ := hex
    have hl : IsLeast (uniformCost ε (replicateRanks h) '' A.P) (badFlag ε + 2) := by
      obtain ⟨g, hg⟩ := A.pNonempty
      refine ⟨⟨g, hg, replicated_uniformCost A ε h g hnp hg⟩, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      exact (replicated_uniformCost A ε h w hnp hw).ge
    have hm : IsGreatest (rankInf A (uniformCost ε) '' A.N) (badFlag ε + 2) := by
      refine ⟨⟨replicateRanks h, A.diagonal h hh, hl.csInf_eq⟩, ?_⟩
      rintro y ⟨f, _, rfl⟩
      obtain ⟨g, hg⟩ := A.pNonempty
      exact (rankInf_le_cost A ε f g hg).trans (uniformCost_upper ε f g)
    exact hm.csSup_eq

/-- The probability of rank n written in factored form. -/
def rankWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n * (1 / 2)

def baseMass (ε : ℕ → Bool) : ℝ := ∑' n, rankWeight n * rankBit ε n

def rankTerm (ε : ℕ → Bool) (p : ℝ) (f g : ℕ → Bool) (n : ℕ) : ℝ :=
  rankWeight n * (rankLevel ε f g n) ^ p

def finiteCost (ε : ℕ → Bool) (p : ℝ) (f g : ℕ → Bool) : ℝ :=
  (∑' n, rankTerm ε p f g n) ^ p⁻¹

def finiteProfile (A : RankClasses) (ε : ℕ → Bool) (p : ℝ) : ℝ :=
  rankValue A (finiteCost ε p)

private theorem weight_pos (n : ℕ) : 0 < rankWeight n := by
  unfold rankWeight
  positivity

private theorem weight_sum : Summable rankWeight :=
  summable_geometric_two.mul_right (1 / 2 : ℝ)

private theorem base_nonneg (ε : ℕ → Bool) (n : ℕ) : 0 ≤ rankWeight n * rankBit ε n := by
  apply mul_nonneg (weight_pos n).le
  unfold rankBit
  split <;> norm_num

theorem baseMass_nonneg (ε : ℕ → Bool) : 0 ≤ baseMass ε :=
  tsum_nonneg (base_nonneg ε)

private theorem base_sum (ε : ℕ → Bool) : Summable (fun n => rankWeight n * rankBit ε n) := by
  apply weight_sum.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (base_nonneg ε n)]
  unfold rankBit
  split
  · rw [mul_one]
  · rw [mul_zero]
    exact (weight_pos n).le

theorem baseMass_eq_zero_iff (ε : ℕ → Bool) :
    baseMass ε = 0 ↔ badFlag ε = 0 := by
  rw [badFlag_eq_zero_iff]
  constructor
  · intro hm j
    cases he : ε j with
    | false => rfl
    | true =>
      have hpos : 0 < baseMass ε := by
        apply (base_sum ε).tsum_pos (base_nonneg ε) (Nat.pair 0 j)
        simpa [rankBit, Nat.unpair_pair, he] using weight_pos (Nat.pair 0 j)
      exact (hpos.ne' hm).elim
  · intro h
    simp [baseMass, rankBit, h]

private theorem term_bound (ε f g : ℕ → Bool) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ‖rankTerm ε p f g n‖ ≤ rankWeight n * (3 : ℝ) ^ p := by
  obtain ⟨hl, hu⟩ := rankLevel_bounds ε f g n
  have hn := (weight_pos n).le
  rw [rankTerm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (Real.rpow_nonneg hl p))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl hu hp.le) hn

private theorem diagonal_term (ε f : ℕ → Bool) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    rankTerm ε p f f n = rankWeight n * rankBit ε n := by
  rw [rankTerm, rankLevel, if_pos rfl, add_zero]
  unfold rankBit
  split
  · rw [Real.one_rpow]
  · rw [Real.zero_rpow hp.ne']

private theorem finiteCost_lower (ε f g : ℕ → Bool) {p : ℝ} (hp : 0 < p) :
    (baseMass ε) ^ p⁻¹ ≤ finiteCost ε p f g := by
  have hs : Summable (rankTerm ε p f g) :=
    (weight_sum.mul_right ((3 : ℝ) ^ p)).of_norm_bounded (term_bound ε f g hp)
  unfold finiteCost
  refine Real.rpow_le_rpow (baseMass_nonneg ε) ?_ (inv_pos.mpr hp).le
  refine (base_sum ε).tsum_le_tsum ?_ hs
  intro n
  rw [← diagonal_term ε f hp n]
  unfold rankTerm
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos n).le
  refine Real.rpow_le_rpow (rankLevel_bounds ε f f n).1 ?_ hp.le
  unfold rankLevel
  rw [if_pos rfl, add_zero]
  apply le_add_of_nonneg_right
  split <;> norm_num

/-- At fixed p the varying table converges by a summable majorant independent of R. -/
theorem rankTable_cost_limit (ε f : ℕ → Bool) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun R => finiteCost ε p f (rankTable f R)) atTop (𝓝 ((baseMass ε) ^ p⁻¹)) := by
  have ht : Tendsto (fun R => ∑' n, rankTerm ε p f (rankTable f R) n)
      atTop (𝓝 (baseMass ε)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun R => rankTerm ε p f (rankTable f R))
      (g := fun n => rankWeight n * rankBit ε n)
      (weight_sum.mul_right ((3 : ℝ) ^ p)) ?_ ?_
    · intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop n] with R hR
      change rankWeight n * rankBit ε n = rankTerm ε p f (rankTable f R) n
      rw [← diagonal_term ε f hp n]
      simp only [rankTerm, rankLevel, rankTable, if_pos hR]
    · exact Eventually.of_forall fun R => term_bound ε f (rankTable f R) hp
  exact ht.rpow_const (Or.inr (inv_pos.mpr hp).le)

theorem finiteProfile_eq (A : RankClasses) (ε : ℕ → Bool) {p : ℝ} (hp : 0 < p) :
    finiteProfile A ε p = (baseMass ε) ^ p⁻¹ := by
  refine rankValue_of_constant A (finiteCost ε p) _ ?_
  intro f _
  have hb : (baseMass ε) ^ p⁻¹ ∈ lowerBounds (finiteCost ε p f '' A.P) := by
    rintro y ⟨g, _, rfl⟩
    exact finiteCost_lower ε f g hp
  refine le_antisymm ?_ (le_csInf (A.pNonempty.image (finiteCost ε p f)) hb)
  apply ge_of_tendsto (rankTable_cost_limit ε f hp)
  have hl : BddBelow (finiteCost ε p f '' A.P) := ⟨_, hb⟩
  exact Eventually.of_forall fun R => csInf_le hl ⟨_, A.tables f R, rfl⟩

theorem finiteProfile_power (A : RankClasses) (ε : ℕ → Bool) {p : ℝ} (hp : 0 < p) :
    finiteProfile A ε p ^ p = baseMass ε := by
  rw [finiteProfile_eq A ε hp, Real.rpow_inv_rpow (baseMass_nonneg ε) hp.ne']

/-- The limit in (85) is taken after optimization. -/
theorem finiteProfile_limit (A : RankClasses) (ε : ℕ → Bool) :
    Tendsto (finiteProfile A ε) atTop (𝓝 (badFlag ε)) := by
  by_cases hz : baseMass ε = 0
  · rw [(baseMass_eq_zero_iff ε).mp hz]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    rw [finiteProfile_eq A ε hp, hz, Real.zero_rpow (inv_pos.mpr hp).ne']
  · have hb : badFlag ε = 1 := by
      have hn : badFlag ε ≠ 0 := fun h => hz ((baseMass_eq_zero_iff ε).mpr h)
      by_cases he : ∃ j, ε j = true
      · rw [badFlag, if_pos he]
      · exact (hn (by rw [badFlag, if_neg he])).elim
    have ht : Tendsto (fun p : ℝ => (baseMass ε) ^ p⁻¹) atTop (𝓝 ((baseMass ε) ^ (0 : ℝ))) :=
      ((Real.continuous_const_rpow hz).tendsto 0).comp tendsto_inv_atTop_zero
    rw [Real.rpow_zero] at ht
    rw [hb]
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact (finiteProfile_eq A ε hp).symm

/-- The cost jump tests the class equality independently of ε. -/
theorem class_jump (A : RankClasses) (ε : ℕ → Bool) :
    Tendsto (fun p => uniformProfile A ε - finiteProfile A ε p) atTop
      (𝓝 (if A.P = A.N then (0 : ℝ) else 2)) := by
  have ht : Tendsto (fun p => uniformProfile A ε - finiteProfile A ε p) atTop
      (𝓝 (uniformProfile A ε - badFlag ε)) :=
    tendsto_const_nhds.sub (finiteProfile_limit A ε)
  have he : uniformProfile A ε - badFlag ε = (if A.P = A.N then 0 else 2) := by
    rw [uniformProfile_eq, add_sub_cancel_left]
  rw [he] at ht
  exact ht

end EmporerAllDimensions.HerglotzDynamics.Cross
end
