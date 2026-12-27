import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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

/-- Equation (83). Each rank has strictly positive mass. The power limit
for each pair of records is taken before the class optimization. -/
theorem finiteCost_limit (ε f g : ℕ → Bool) :
    Tendsto (fun p : ℝ => finiteCost ε p f g) atTop (𝓝 (uniformCost ε f g)) := by
  let M := uniformCost ε f g
  have hM : 0 ≤ M := (rankLevel_bounds ε f g 0).1.trans (uniformCost_lower ε f g 0)
  have ws : HasSum rankWeight 1 := by
    have hh := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ))
      (by norm_num) (by norm_num)).mul_right (1/2)
    norm_num at hh
    exact hh
  have sm (p : ℝ) (hp : 0 < p) : Summable (rankTerm ε p f g) :=
    (weight_sum.mul_right ((3 : ℝ) ^ p)).of_norm_bounded (term_bound ε f g hp)
  have nn (p : ℝ) (n : ℕ) : 0 ≤ rankTerm ε p f g n :=
    mul_nonneg (weight_pos n).le (Real.rpow_nonneg (rankLevel_bounds ε f g n).1 _)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ : ∃ n, a < rankLevel ε f g n := by
      by_contra h
      apply ha.not_ge
      apply csSup_le (Set.range_nonempty (rankLevel ε f g))
      rintro y ⟨k,rfl⟩
      exact le_of_not_gt (fun hk => h ⟨k,hk⟩)
    have ht : Tendsto (fun p : ℝ => rankWeight n ^ p⁻¹) atTop (𝓝 (rankWeight n ^ (0 : ℝ))) :=
      ((Real.continuous_const_rpow (weight_pos n).ne').tendsto 0).comp tendsto_inv_atTop_zero
    rw [Real.rpow_zero] at ht
    have ht' := ht.mul_const (rankLevel ε f g n)
    rw [one_mul] at ht'
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 ht').1 _ hn] with p hp hlt
    have hle := (sm p hp).le_tsum n (fun k _ => nn p k)
    have hrt := Real.rpow_le_rpow (nn p n) hle (inv_pos.mpr hp).le
    rw [rankTerm, Real.mul_rpow (weight_pos n).le
      (Real.rpow_nonneg (rankLevel_bounds ε f g n).1 _),
      Real.rpow_rpow_inv (rankLevel_bounds ε f g n).1 hp.ne'] at hrt
    exact lt_of_lt_of_le hlt hrt
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hu := ws.mul_right (M ^ p)
    have hle : (∑' n, rankTerm ε p f g n) ≤ M ^ p := by
      have h := (sm p hp).tsum_le_tsum (fun n =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rankLevel_bounds ε f g n).1
          (uniformCost_lower ε f g n) hp.le) (weight_pos n).le) hu.summable
      rwa [hu.tsum_eq, one_mul] at h
    have hrt := Real.rpow_le_rpow (tsum_nonneg (nn p)) hle (inv_pos.mpr hp).le
    rw [Real.rpow_rpow_inv hM hp.ne'] at hrt
    exact lt_of_le_of_lt hrt ha

/-- For the first distinct column, its occurrence at row one eliminates
the ambiguous binary expansion of its occurrence at row zero. -/
theorem mass_gap_signed (x y : ℕ → Bool) (j : ℕ)
    (hprev : ∀ i, i < j → x i = y i) (hx : x j = true) (hy : y j = false) :
    (1/2 : ℝ) ^ Nat.pair 1 j ≤ baseMass x - baseMass y := by
  let n := Nat.pair 0 j
  let m := Nat.pair 1 j
  have hn : n < m := Nat.pair_lt_pair_left j (by decide)
  let d (i : ℕ) := rankWeight i * rankBit x i - rankWeight i * rankBit y i
  have sd : Summable d := (base_sum x).sub (base_sum y)
  have he (k : ℕ) : d (Nat.pair k j) = rankWeight (Nat.pair k j) := by
    simp [d, rankBit, hx, hy]
  have hpre : (∑ i ∈ Finset.range n, d i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hl := Finset.mem_range.mp hi
    have hi' : (Nat.unpair i).2 < j := by
      by_contra! h
      have hh : Nat.pair 0 j ≤ Nat.pair (Nat.unpair i).1 (Nat.unpair i).2 := by
        have h1 : Nat.pair 0 j ≤ Nat.pair 0 (Nat.unpair i).2 :=
          (show StrictMono (fun k => Nat.pair 0 k) from fun _ _ hlt => Nat.pair_lt_pair_right _ hlt).monotone h
        exact h1.trans (show Nat.pair 0 (Nat.unpair i).2 ≤
            Nat.pair (Nat.unpair i).1 (Nat.unpair i).2 from
          (show StrictMono (fun k => Nat.pair k (Nat.unpair i).2) from
            fun _ _ hlt => Nat.pair_lt_pair_left _ hlt).monotone (Nat.zero_le _))
      rw [Nat.pair_unpair] at hh
      exact (not_le_of_gt hl) hh
    simp [d, rankBit, hprev _ hi']
  have hs := sd.sum_add_tsum_nat_add (n+1)
  have hd : (∑' i, d i) = baseMass x - baseMass y :=
    (base_sum x).tsum_sub (base_sum y)
  rw [Finset.sum_range_succ, hpre, zero_add, show d n = rankWeight n from he 0, hd] at hs
  have sw : HasSum (fun i => rankWeight (i + (n+1))) (rankWeight n) := by
    have hg := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ))
      (by norm_num) (by norm_num)).mul_right ((1/2 : ℝ)^(n+1) * (1/2))
    have hval : (1 - (1/2 : ℝ))⁻¹ * ((1/2 : ℝ)^(n+1) * (1/2)) = rankWeight n := by
      rw [pow_succ, rankWeight]
      ring
    rw [hval] at hg
    simpa only [rankWeight, pow_add, mul_assoc] using hg
  have sd' := (summable_nat_add_iff (f := d) (n+1)).mpr sd
  have hnneg (i : ℕ) : 0 ≤ d i + rankWeight i := by
    have hp := weight_pos i
    unfold d rankBit
    split <;> split <;> linarith
  have hlo := (sd'.add sw.summable).le_tsum (m - (n+1))
    (fun i _ => hnneg (i + (n+1)))
  rw [sd'.tsum_add sw.summable, sw.tsum_eq, Nat.sub_add_cancel hn,
    show d m = rankWeight m from he 1, add_comm _ (rankWeight n), hs] at hlo
  exact le_trans (show (1/2 : ℝ)^m ≤ rankWeight m + rankWeight m by
    unfold rankWeight; linarith) hlo

theorem mass_gap (x y : ℕ → Bool) (j : ℕ)
    (hprev : ∀ i, i < j → x i = y i) (hne : x j ≠ y j) :
    (1/2 : ℝ) ^ Nat.pair 1 j ≤ |baseMass x - baseMass y| := by
  cases hx : x j <;> cases hy : y j
  · exact (hne (hx.trans hy.symm)).elim
  · rw [abs_sub_comm]
    exact (mass_gap_signed y x j (fun i hi => (hprev i hi).symm) hy hx).trans (le_abs_self _)
  · exact (mass_gap_signed x y j hprev hx hy).trans (le_abs_self _)
  · exact (hne (hx.trans hy.symm)).elim

theorem baseMass_injective : Function.Injective baseMass := by
  intro x y he
  by_contra hne
  have hex : ∃ j, x j ≠ y j := not_forall.mp (fun h => hne (funext h))
  have hp : ∀ i, i < Nat.find hex → x i = y i :=
    fun _ hi => not_not.mp (Nat.find_min hex hi)
  have h := mass_gap x y _ hp (Nat.find_spec hex)
  rw [he, sub_self, abs_zero] at h
  exact (not_le_of_gt (by positivity)) h

theorem profile_one_injective (A : RankClasses) :
    Function.Injective (fun ε => finiteProfile A ε 1) := by
  intro x y he
  apply baseMass_injective
  simpa only [finiteProfile_eq A _ (by norm_num : (0 : ℝ) < 1), inv_one,
    Real.rpow_one] using he

end EmporerAllDimensions.HerglotzDynamics.Cross
end
