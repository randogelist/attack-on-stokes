import Erdos128Transfer.Spine.Rounding
import Erdos128Transfer.Spine.Simple

/-! Return to an actual finite subset. Edge incidence is counted in both
directions, so the final natural-number multiplier is 25. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos128Transfer
variable {ι : Type*}

def mark (S : Finset ι) : ι → ℝ := fun i => if i ∈ S then 1 else 0
def ones (ι : Type*) : ι → ℝ := fun _ => 1

variable [Fintype ι]

theorem mark_nonneg (S : Finset ι) : 0 ≤ mark S := by
  intro i
  change 0 ≤ mark S i
  unfold mark
  split <;> norm_num

theorem mark_sum (S : Finset ι) (f : ι → ℝ) :
    (∑ i, mark S i * f i) = ∑ i ∈ S, f i := by
  calc
    _ = ∑ i ∈ S, mark S i * f i := by
      symm
      exact sum_subset (subset_univ S) (fun i _ hi => by simp [mark, hi])
    _ = _ := sum_congr rfl fun i hi => by simp [mark, hi]

theorem mark_mass (S : Finset ι) : mass (mark S) = (S.card : ℝ) := by
  simpa [mass, nsmul_eq_mul] using mark_sum S (fun _ => 1)

theorem mass_mono {x y : ι → ℝ} (h : x ≤ y) : mass x ≤ mass y :=
  sum_le_sum fun i _ => h i

def fullSites (y : ι → ℝ) : Finset ι := univ.filter (fun i => y i = 1)

theorem mark_lower {y : ι → ℝ} (hy : InBox (ones ι) y) :
    mark (fullSites y) ≤ y := by
  intro i
  have hi : 0 ≤ y i := hy.1 i
  by_cases h : y i = 1
  · simp [mark, fullSites, h]
  · simp [mark, fullSites, h, hi]

/-- Every residual amount belongs to a free site. If there is one, its
mass is strictly below one, including for odd-order graphs. -/
theorem mass_lt_card_succ {y : ι → ℝ} (hy : InBox (ones ι) y)
    (hf : (freeSites (ones ι) y).card ≤ 1) :
    mass y < ((fullSites y).card : ℝ) + 1 := by
  let S := fullSites y
  let T := freeSites (ones ι) y
  have hfree (k : ι) (hk : k ∉ T) : y k ≤ mark S k := by
    have hu : y k ≤ 1 := hy.2 k
    by_cases h : y k = 1
    · simp [S, fullSites, mark, h]
    have hn : y k ≤ 0 := by
      by_contra! hp
      exact hk ((free_iff (ones ι) y k).mpr ⟨hp, lt_of_le_of_ne hu h⟩)
    exact hn.trans (mark_nonneg S k)
  by_cases he : T.Nonempty
  · obtain ⟨i, hi⟩ := he
    have hu : y i < 1 := ((free_iff (ones ι) y i).mp hi).2
    have hm : y ≤ mark S + y i • atom i := by
      intro k
      change y k ≤ mark S k + y i * atom i k
      by_cases h : k = i
      · subst k
        rw [show atom i i = 1 by simp [atom], mul_one]
        linarith only [show 0 ≤ mark S i from mark_nonneg S i]
      · have hk : k ∉ T := by
          intro hkt
          have hsub : ({k, i} : Finset ι) ⊆ T := by
            intro j hj
            simp only [mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact hkt
            · exact hi
          have hh := (card_le_card hsub).trans hf
          simp [h] at hh
        simpa [atom, h] using hfree k hk
    have hm' := mass_mono hm
    rw [mass_add, mass_smul, mass_atom, mark_mass, mul_one] at hm'
    change mass y < (S.card : ℝ) + 1
    exact hm'.trans_lt (by linarith only [hu])
  · have hm : y ≤ mark S := fun k => hfree k (fun h => he ⟨k, h⟩)
    have hh := mass_mono hm
    rw [mark_mass] at hh
    change mass y < (S.card : ℝ) + 1
    exact hh.trans_lt (by linarith)

theorem half_card {y : ι → ℝ} (hy : InBox (ones ι) y)
    (hf : (freeSites (ones ι) y).card ≤ 1)
    (hm : mass y = (Fintype.card ι : ℝ)/2) :
    (fullSites y).card = Fintype.card ι / 2 := by
  have hu := mass_lt_card_succ hy hf
  have hl := mass_mono (mark_lower hy)
  rw [mark_mass] at hl
  have hu' : Fintype.card ι < 2 * ((fullSites y).card + 1) := by
    have h : (Fintype.card ι : ℝ) < 2 * (((fullSites y).card : ℝ) + 1) := by linarith
    exact_mod_cast h
  have hl' : 2 * (fullSites y).card ≤ Fintype.card ι := by
    have h : 2 * ((fullSites y).card : ℝ) ≤ (Fintype.card ι : ℝ) := by linarith
    exact_mod_cast h
  omega

def uniform (ι : Type*) [Fintype ι] : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹

namespace Graph
variable (G : Graph ι)

theorem monotone_cost {x y : ι → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    G.cost x ≤ G.cost y := by
  unfold cost
  rw [pair_sum, pair_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    (by norm_num)
  have he : 0 ≤ G.adj i j := by rcases G.bit i j with h | h <;> simp [h]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hxy i) he) (hxy j) (hx j)
    (mul_nonneg he ((hx i).trans (hxy i)))

theorem pair_mark (S : Finset ι) :
    G.pair (mark S) (mark S) = ∑ i ∈ S, ∑ j ∈ S, G.adj i j := by
  unfold pair
  rw [mark_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold degree
  simpa only [mul_comm] using mark_sum S (G.adj i)

/-- Box-to-subset rounding for arbitrary cost, with no density premise. -/
theorem round_subset {x : ι → ℝ} (hx : Half (uniform ι) x) :
    ∃ S : Finset ι, S.card = Fintype.card ι / 2 ∧
      G.cost (mark S) ≤ (Fintype.card ι : ℝ)^2 * G.cost x := by
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hb : InBox (ones ι) (n • x) := by
    constructor
    · exact fun i => mul_nonneg hn (show 0 ≤ x i from hx.1 i)
    · intro i
      have hh : x i ≤ n⁻¹ := hx.2.1 i
      change n * x i ≤ 1
      rcases hn.eq_or_lt with he | hp
      · rw [← he, zero_mul]
        norm_num
      · exact (mul_le_mul_of_nonneg_left hh hn).trans_eq (mul_inv_cancel₀ hp.ne')
  obtain ⟨y, hy, hm, hc, hf⟩ := G.round_profile hb
  have hy' : mass y = (Fintype.card ι : ℝ)/2 := by
    rw [hm, mass_smul, hx.2.2]
    change n * (1/2) = n/2
    ring
  refine ⟨fullSites y, half_card hy hf hy', ?_⟩
  rw [cost_smul] at hc
  exact (G.monotone_cost (mark_nonneg _) (mark_lower hy)).trans hc

end Graph

/-- Twice the number of induced edges in S, as a natural number. -/
def incidence (H : SimpleGraph ι) (S : Finset ι) : ℕ :=
  ∑ i ∈ S, (S.filter (fun j => H.Adj i j)).card

theorem incidence_eq (H : SimpleGraph ι) (ht : NoTriangle H) (S : Finset ι) :
    (incidence H S : ℝ) = 2 * (ofSimple H ht).cost (mark S) := by
  have twice (a : ℝ) : 2 * (a / 2) = a := by ring
  rw [Graph.cost, Graph.pair_mark, twice]
  unfold incidence
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  change ((S.filter (fun j => H.Adj i j)).card : ℝ) =
    ∑ j ∈ S, if H.Adj i j then (1:ℝ) else 0
  rw [← sum_filter]
  simp [nsmul_eq_mul]

/-- Integer conclusion in ordered-incidence form. -/
def SparseSubset (H : SimpleGraph ι) : Prop :=
  ∃ S : Finset ι, S.card = Fintype.card ι / 2 ∧
    2*S.card + 1 ≥ Fintype.card ι ∧ 25 * incidence H S ≤ (Fintype.card ι)^2

theorem integer_of_half (H : SimpleGraph ι) (ht : NoTriangle H)
    {x : ι → ℝ} (hx : Half (uniform ι) x) (hc : (ofSimple H ht).cost x ≤ 1/50) :
    SparseSubset H := by
  obtain ⟨S, hsz, hs⟩ := (ofSimple H ht).round_subset hx
  refine ⟨S, hsz, by omega, ?_⟩
  have h : 25 * (incidence H S : ℝ) ≤ (Fintype.card ι : ℝ)^2 := by
    rw [incidence_eq H ht]
    linarith only [hs, mul_le_mul_of_nonneg_left hc (sq_nonneg (Fintype.card ι : ℝ))]
  exact_mod_cast h

end Erdos128Transfer
