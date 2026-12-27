import Erdos128Transfer.Spine.Integer
import Erdos128Transfer.Spine.Certificates

/-! A finite index for every saturated profile, with a possible pivot.
The tests never take cost minimality as a hypothesis. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos128Transfer
variable {ι : Type*} [Fintype ι]

abbrev ProfileIndex (ι : Type*) := Finset ι × ι

def baseAt (w : ι → ℝ) (S : Finset ι) : ι → ℝ :=
  fun i => if i ∈ S then w i else 0

def atIndex (w : ι → ℝ) (k : ProfileIndex ι) : ι → ℝ :=
  let b := baseAt w k.1
  b + (1/2 - mass b) • atom k.2

def allowed (w : ι → ℝ) : Finset (ProfileIndex ι) :=
  univ.filter (fun k => Half w (atIndex w k))

theorem mem_allowed (w : ι → ℝ) (k : ProfileIndex ι) :
    k ∈ allowed w ↔ Half w (atIndex w k) := by simp [allowed]

theorem pivot_exists [Nonempty ι] (S : Finset ι) (hs : S.card ≤ 1) :
    ∃ p : ι, ∀ j ∈ S, j = p := by
  by_cases h : S.Nonempty
  · obtain ⟨p,hp⟩ := h
    refine ⟨p, ?_⟩
    intro j hj
    by_contra hn
    have hh : ({j,p} : Finset ι) ⊆ S := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hj
      · exact hp
    have htwo := (card_le_card hh).trans hs
    simp [hn] at htwo
  · exact ⟨Classical.choice (inferInstance : Nonempty ι), fun j hj => False.elim (h ⟨j,hj⟩)⟩

/-- All but one coordinate of y are either full or zero. -/
theorem index_of_profile [Nonempty ι] {w y : ι → ℝ} (hy : Half w y)
    (hf : (freeSites w y).card ≤ 1) : ∃ k ∈ allowed w, atIndex w k = y := by
  obtain ⟨p, hp⟩ := pivot_exists (freeSites w y) hf
  let S := univ.filter (fun i => y i = w i)
  let b := baseAt w S
  let t := y p - b p
  have he : b + t • atom p = y := by
    funext j
    change b j + t * atom p j = y j
    by_cases hj : j = p
    · subst j
      rw [show atom p p = 1 by simp [atom], mul_one]
      dsimp only [t]
      ring
    have hz : atom p j = 0 := by simp [atom, hj]
    rw [hz, mul_zero, add_zero]
    by_cases hfull : y j = w j
    · simp [b, baseAt, S, hfull]
    have hn : y j ≤ 0 := by
      by_contra! hpos
      exact hj (hp j ((free_iff w y j).mpr
        ⟨hpos, lt_of_le_of_ne (hy.2.1 j) hfull⟩))
    have hj0 := le_antisymm hn (show 0 ≤ y j from hy.1 j)
    have hmem : j ∉ S := by simp [S, hfull]
    change (if j ∈ S then w j else 0) = y j
    rw [if_neg hmem, hj0]
  have hm := congrArg mass he
  rw [mass_add, mass_smul, mass_atom, hy.2.2] at hm
  have hidx : atIndex w (S,p) = y := by
    change b + (1/2 - mass b) • atom p = y
    rw [show 1/2 - mass b = t by linarith only [hm]]
    exact he
  exact ⟨(S,p), (mem_allowed _ _).mpr (by rw [hidx]; exact hy), hidx⟩

theorem half_exists {w : ι → ℝ} (hw : mass w = 1) (hp : 0 ≤ w) :
    Half w ((1/2 : ℝ) • w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (show 0 ≤ w j from hp j)
  · intro j
    change (1/2 : ℝ) * w j ≤ w j
    linarith only [show 0 ≤ w j from hp j]
  · rw [mass_smul, hw, mul_one]

namespace Graph
variable (G : Graph ι)

theorem index_below [Nonempty ι] {w x : ι → ℝ} (hx : Half w x) :
    ∃ k ∈ allowed w, G.cost (atIndex w k) ≤ G.cost x := by
  obtain ⟨y, hy, hm, hc, hf⟩ :=
    G.round_profile (w := w) (x := x) ⟨hx.1, hx.2.1⟩
  obtain ⟨k, hk, he⟩ := index_of_profile (w := w) (y := y)
    ⟨hy.1,hy.2,hm.trans hx.2.2⟩ hf
  exact ⟨k, hk, by rw [he]; exact hc⟩

theorem best_index [Nonempty ι] {w : ι → ℝ} (hp : 0 ≤ w) (hw : mass w = 1) :
    ∃ k ∈ allowed w, ∀ x, Half w x → G.cost (atIndex w k) ≤ G.cost x := by
  obtain ⟨i, hi, _⟩ := G.index_below (half_exists hw hp)
  obtain ⟨k, hk, hmin⟩ := exists_min_image (allowed w)
    (fun j => G.cost (atIndex w j)) ⟨i,hi⟩
  refine ⟨k, hk, ?_⟩
  intro x hx
  obtain ⟨j, hj, hle⟩ := G.index_below hx
  exact (hmin j hj).trans hle

theorem strict24_finite [Nonempty ι] {w x : ι → ℝ} (hx : Half w x) :
    G.Strict24 w x ↔ ∃ k ∈ allowed w, G.cost (atIndex w k) < G.cost x := by
  constructor
  · intro h
    obtain ⟨y, hy, hc⟩ := (G.strict24_iff hx).mp h
    obtain ⟨k, hk, he⟩ := G.index_below hy
    exact ⟨k, hk, he.trans_lt hc⟩
  · rintro ⟨k,hk,hc⟩
    exact G.descent24 hx ((mem_allowed w k).mp hk) hc

/-- The maximum feasible singleton exchange is exactly (20). -/
def Local20 (w x : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < x i → x j < w j →
    G.adj i j * min (x i) (w j - x j) ≤ G.degree x j - G.degree x i

theorem local20_of_stuck {w x : ι → ℝ} (hx : Half w x) (hn : ¬ G.Strict24 w x) :
    G.Local20 w x := by
  intro i j hne hi hj
  exact G.singleton20 hx hn hne (lt_min hi (sub_pos.mpr hj))
    (min_le_left _ _) (min_le_right _ _)

/-- Exact reformulation for a fixed weighted graph. It quantifies over
all local candidates, without assuming that any proposed one is cheapest. -/
theorem finite_escape_iff [Nonempty ι] {w : ι → ℝ} (hp : 0 ≤ w) (hw : mass w = 1) :
    (∃ y, Half w y ∧ G.cost y ≤ 1/50) ↔
      ∀ k ∈ allowed w, 1/50 < G.cost (atIndex w k) →
        G.Local20 w (atIndex w k) → G.Strict24 w (atIndex w k) := by
  constructor
  · rintro ⟨y,hy,hcost⟩ k hk hq _
    exact G.descent24 ((mem_allowed w k).mp hk) hy (hcost.trans_lt hq)
  · intro escape
    obtain ⟨k,hk,hmin⟩ := G.best_index hp hw
    have hx := (mem_allowed w k).mp hk
    refine ⟨atIndex w k, hx, ?_⟩
    by_contra! hq
    have hn : ¬ G.Strict24 w (atIndex w k) := by
      intro ht
      obtain ⟨y,hy,hlt⟩ := (G.strict24_iff hx).mp ht
      exact (not_lt_of_ge (hmin y hy)) hlt
    exact hn (escape k hk hq (G.local20_of_stuck hx hn))

/-- Finite sufficient condition. Only the local exchange filter appears
on the input side. The universal claim that a test fires remains open. -/
def CoversLocal (w : ι → ℝ) : Prop :=
  ∀ k ∈ allowed w, 1/50 < G.cost (atIndex w k) →
    G.Local20 w (atIndex w k) → G.Test w (atIndex w k)

theorem sparse_of_cover [Nonempty ι] {w : ι → ℝ} (hp : 0 ≤ w) (hw : mass w = 1)
    (hcover : G.CoversLocal w) : ∃ y, Half w y ∧ G.cost y ≤ 1/50 := by
  apply (G.finite_escape_iff hp hw).mpr
  intro k hk hq hlocal
  exact G.transfer_of_test hw ((mem_allowed w k).mp hk) hq (hcover k hk hq hlocal)

end Graph

theorem uniform_mass [Nonempty ι] : mass (uniform ι) = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Fintype.card ι from Fintype.card_pos).ne'
  simp only [uniform, mass, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hn

theorem uniform_nonneg : 0 ≤ uniform ι := by
  intro i
  change 0 ≤ (Fintype.card ι : ℝ)⁻¹
  positivity

theorem integer_of_cover [Nonempty ι] (H : SimpleGraph ι) (ht : NoTriangle H)
    (hc : (ofSimple H ht).CoversLocal (uniform ι)) : SparseSubset H := by
  obtain ⟨y,hy,hq⟩ := (ofSimple H ht).sparse_of_cover uniform_nonneg uniform_mass hc
  exact integer_of_half H ht hy hq

end Erdos128Transfer
