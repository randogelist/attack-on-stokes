import Erdos128Transfer.Spine.Transfer

/-! Finite descent to a box profile, and the exchange inequality (20).
All index sets may be empty. Weights may vanish. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos128Transfer

variable {ι : Type*}

def atom (i : ι) : ι → ℝ := fun k => if k = i then 1 else 0
def InBox (w x : ι → ℝ) : Prop := 0 ≤ x ∧ x ≤ w

variable [Fintype ι]

def freeSites (w x : ι → ℝ) : Finset ι :=
  univ.filter (fun i => 0 < x i ∧ x i < w i)

theorem free_iff (w x : ι → ℝ) (i : ι) :
    i ∈ freeSites w x ↔ 0 < x i ∧ x i < w i := by
  simp [freeSites]

theorem mass_atom (i : ι) : mass (atom i) = 1 := by
  simp [mass, atom]

def shift (x : ι → ℝ) (i j : ι) (t : ℝ) : ι → ℝ :=
  x - t • atom i + t • atom j

theorem shift_mass (x : ι → ℝ) (i j : ι) (t : ℝ) : mass (shift x i j t) = mass x := by
  rw [shift, mass_add, mass_sub, mass_smul, mass_smul, mass_atom, mass_atom]
  ring

theorem shift_from (x : ι → ℝ) {i j : ι} (h : i ≠ j) (t : ℝ) :
    shift x i j t i = x i - t := by simp [shift, atom, h]

theorem shift_to (x : ι → ℝ) {i j : ι} (h : i ≠ j) (t : ℝ) :
    shift x i j t j = x j + t := by simp [shift, atom, h.symm]

theorem shift_other (x : ι → ℝ) {i j k : ι} (hi : k ≠ i) (hj : k ≠ j) (t : ℝ) :
    shift x i j t k = x k := by simp [shift, atom, hi, hj]

theorem shift_box {w x : ι → ℝ} (hx : InBox w x) {i j : ι} (hne : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) (hfrom : t ≤ x i) (hto : t ≤ w j - x j) :
    InBox w (shift x i j t) := by
  have hh (k : ι) : 0 ≤ shift x i j t k ∧ shift x i j t k ≤ w k := by
    by_cases hki : k = i
    · subst k
      rw [shift_from x hne]
      exact ⟨sub_nonneg.mpr hfrom, (sub_le_self _ ht).trans (hx.2 i)⟩
    by_cases hkj : k = j
    · subst k
      rw [shift_to x hne]
      exact ⟨add_nonneg (hx.1 j) ht, by linarith⟩
    rw [shift_other x hki hkj]
    exact ⟨hx.1 k, hx.2 k⟩
  exact ⟨fun k => (hh k).1, fun k => (hh k).2⟩

namespace Graph
variable (G : Graph ι)

theorem diag_zero (i : ι) : G.adj i i = 0 := by
  rcases G.bit i i with h | h
  · exact h
  · have hh := G.triangle i i i
    simp [h] at hh

theorem atom_pair (i : ι) (x : ι → ℝ) : G.pair (atom i) x = G.degree x i := by
  simp [pair, atom, ite_mul]

theorem atom_atom (i j : ι) : G.pair (atom i) (atom j) = G.adj i j := by
  rw [atom_pair]
  simp [degree, atom, mul_ite]

theorem atom_cost (i : ι) : G.cost (atom i) = 0 := by
  rw [cost, atom_atom, diag_zero, zero_div]

theorem shift_cost (x : ι → ℝ) (i j : ι) (t : ℝ) :
    G.cost (shift x i j t) =
      G.cost x + t * (G.degree x j - G.degree x i) - G.adj i j * t^2 := by
  rw [shift, balance22, cost_smul, cost_smul, atom_cost, atom_cost,
    pair_sub_right, pair_smul_right, pair_smul_right, pair_smul_left, pair_smul_right,
    G.pair_comm x (atom j), G.pair_comm x (atom i),
    G.atom_atom i j, G.atom_pair j x, G.atom_pair i x]
  ring

/-- A failed strict transfer forces every positive feasible singleton test. -/
theorem singleton20 {w x : ι → ℝ} (hx : Half w x) (hno : ¬ G.Strict24 w x)
    {i j : ι} (hne : i ≠ j) {t : ℝ} (ht : 0 < t)
    (hi : t ≤ x i) (hj : t ≤ w j - x j) :
    G.adj i j * t ≤ G.degree x j - G.degree x i := by
  have hb := shift_box (w := w) (x := x) ⟨hx.1,hx.2.1⟩ hne ht.le hi hj
  have hy : Half w (shift x i j t) :=
    ⟨hb.1, hb.2, (shift_mass x i j t).trans hx.2.2⟩
  have hcost : G.cost x ≤ G.cost (shift x i j t) :=
    le_of_not_gt fun h => hno (G.descent24 hx hy h)
  rw [shift_cost] at hcost
  refine le_of_mul_le_mul_left ?_ ht
  linarith only [hcost]

private theorem directed_step {w x : ι → ℝ} (hx : InBox w x)
    {i j : ι} (hi : i ∈ freeSites w x) (hj : j ∈ freeSites w x) (hne : i ≠ j)
    (hdeg : G.degree x j ≤ G.degree x i) :
    ∃ y, InBox w y ∧ mass y = mass x ∧ G.cost y ≤ G.cost x ∧
      (freeSites w y).card < (freeSites w x).card := by
  let t := min (x i) (w j - x j)
  let y := shift x i j t
  have ht : 0 < t := lt_min ((free_iff w x i).mp hi).1
    (sub_pos.mpr ((free_iff w x j).mp hj).2)
  have hy : InBox w y :=
    shift_box hx hne ht.le (min_le_left _ _) (min_le_right _ _)
  have hcost : G.cost y ≤ G.cost x := by
    have ha : 0 ≤ G.adj i j := by rcases G.bit i j with h | h <;> simp [h]
    have hm := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hdeg)
    rw [show y = shift x i j t from rfl, shift_cost]
    linarith only [hm, mul_nonneg ha (sq_nonneg t)]
  refine ⟨y, hy, shift_mass x i j t, hcost, card_lt_card ?_⟩
  constructor
  · intro k hk
    by_cases hki : k = i
    · subst k
      exact hi
    by_cases hkj : k = j
    · subst k
      exact hj
    rw [free_iff] at hk ⊢
    change 0 < shift x i j t k ∧ shift x i j t k < w k at hk
    rw [shift_other x hki hkj] at hk
    exact hk
  · intro hsub
    rcases le_total (x i) (w j - x j) with h | h
    · have hp : 0 < shift x i j t i := ((free_iff w y i).mp (hsub hi)).1
      rw [shift_from x hne, show t = x i from min_eq_left h, sub_self] at hp
      exact lt_irrefl _ hp
    · have hp : shift x i j t j < w j := ((free_iff w y j).mp (hsub hj)).2
      rw [shift_to x hne, show t = w j - x j from min_eq_right h] at hp
      linarith

theorem profile_step {w x : ι → ℝ} (hx : InBox w x) (h : 1 < (freeSites w x).card) :
    ∃ y, InBox w y ∧ mass y = mass x ∧ G.cost y ≤ G.cost x ∧
      (freeSites w y).card < (freeSites w x).card := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (freeSites w x).card by omega)
  have he : ∃ j ∈ freeSites w x, i ≠ j := by
    by_contra! hbad
    have he' : freeSites w x ⊆ {i} := by
      intro j hj
      exact mem_singleton.mpr (hbad j hj).symm
    have hh := card_le_card he'
    rw [card_singleton] at hh
    omega
  obtain ⟨j, hj, hne⟩ := he
  rcases le_total (G.degree x j) (G.degree x i) with hji | hij
  · exact G.directed_step hx hi hj hne hji
  · exact G.directed_step hx hj hi hne.symm hij

/-- BX26.8 profile reduction by strict decrease of the number of free sites. -/
theorem round_profile {w x : ι → ℝ} (hx : InBox w x) :
    ∃ y, InBox w y ∧ mass y = mass x ∧ G.cost y ≤ G.cost x ∧
      (freeSites w y).card ≤ 1 := by
  suffices hh : ∀ n : ℕ, ∀ z, InBox w z → (freeSites w z).card ≤ n →
      ∃ y, InBox w y ∧ mass y = mass z ∧ G.cost y ≤ G.cost z ∧
        (freeSites w y).card ≤ 1 from hh _ x hx le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz hc
    exact ⟨z, hz, rfl, le_rfl, by omega⟩
  | succ n ih =>
    intro z hz hc
    rcases le_or_gt (freeSites w z).card 1 with h | h
    · exact ⟨z, hz, rfl, le_rfl, h⟩
    obtain ⟨u, hu, hm, hcost, hcard⟩ := G.profile_step hz h
    obtain ⟨y, hy, he, hle, hsmall⟩ := ih u hu (by omega)
    exact ⟨y, hy, he.trans hm, hle.trans hcost, hsmall⟩

theorem strict24_profile {w x : ι → ℝ} (hx : Half w x) :
    G.Strict24 w x ↔ ∃ y, Half w y ∧ (freeSites w y).card ≤ 1 ∧ G.cost y < G.cost x := by
  constructor
  · intro ht
    obtain ⟨z, hz, hlt⟩ := (G.strict24_iff hx).mp ht
    obtain ⟨y, hy, hm, hc, hsmall⟩ :=
      G.round_profile (w := w) (x := z) ⟨hz.1, hz.2.1⟩
    exact ⟨y, ⟨hy.1, hy.2, hm.trans hz.2.2⟩, hsmall, hc.trans_lt hlt⟩
  · rintro ⟨y, hy, _, hc⟩
    exact G.descent24 hx hy hc

end Graph
end Erdos128Transfer
