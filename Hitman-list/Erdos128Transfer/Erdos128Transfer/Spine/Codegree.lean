import Erdos128Transfer.Spine.Transfer

/-! BX26.13, equation (34) by the proportional exclusion following (33).
No sorting of sites and no minimum support hypothesis are used. -/
noncomputable section
open Finset
namespace Erdos128Transfer.Graph
variable {ι : Type*} [Fintype ι] (G : Graph ι)

def exclusion (a o : ι → ℝ) : ι → ℝ :=
  fun i => 3 * (o i * G.degree a i)

theorem exclusion_box {a o : ι → ℝ} (ha : 0 ≤ a) (ho : 0 ≤ o)
    (hma : mass a = 1/3) : 0 ≤ G.exclusion a o ∧ G.exclusion a o ≤ o := by
  constructor
  · intro j
    exact mul_nonneg (by norm_num) (mul_nonneg (ho j) (G.degree_nonneg ha j))
  · intro j
    have hu : G.degree a j ≤ 1/3 := by
      rw [← hma]
      exact sum_le_sum fun k _ => (G.part_box ha j).2 k
    change 3 * (o j * G.degree a j) ≤ o j
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ o j from ho j)]

theorem exclusion_mass (a o : ι → ℝ) :
    mass (G.exclusion a o) = 3 * G.pair o a := by
  simp only [mass, exclusion, pair, mul_sum]

theorem second_moment (a o : ι → ℝ) :
    (3/2 : ℝ) * (∑ j, o j * (G.degree a j - 1/6)^2) =
      G.pair (G.exclusion a o) a / 2 - G.pair o a / 2 + mass o / 24 := by
  unfold pair mass
  simp only [div_eq_mul_inv, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold exclusion
  ring

/-- Raw common-neighbor mass at i,j is degree (part w i) j.
At regular degree 1/3 the law outside N(i) has normalization 3/2. -/
def outsideVariance (w : ι → ℝ) (i : ι) : ℝ :=
  (3/2 : ℝ) * ∑ j, (w - G.part w i) j * (G.degree (G.part w i) j - 1/6)^2

theorem variance34 {w x : ι → ℝ} (hw : mass w = 1) (hx : Half w x)
    (hreg : ∀ i, G.degree w i = 1/3) (hno : ¬ G.Strict24 w x) (i : ι) :
    G.outsideVariance w i ≤ 1/32 - G.cost x := by
  let a := G.part w i
  let o := w - a
  let b := G.exclusion a o
  have hw0 : 0 ≤ w := hx.1.trans hx.2.1
  obtain ⟨ha, haw⟩ := G.part_box hw0 i
  have ho : 0 ≤ o := sub_nonneg.mpr haw
  have hma : mass a = 1/3 := hreg i
  have hmo : mass o = 2/3 := by
    change mass (w-a) = _
    rw [mass_sub, hw, hma]
    norm_num
  have hi : G.cost a = 0 := G.part_independent w i
  have hii : G.pair a a = 0 := by unfold cost at hi; linarith
  have hh : G.pair a w = 1/9 := by
    unfold pair
    simp only [hreg, ← sum_mul]
    change mass a * (1/3) = _
    rw [hma]
    norm_num
  have hcross : G.pair o a = 1/9 := by
    change G.pair (w-a) a = _
    rw [pair_sub_left, G.pair_comm w a, hh, hii, sub_zero]
  have hmb : mass b = 1/3 := by
    change mass (G.exclusion a o) = _
    rw [exclusion_mass, hcross]
    norm_num
  obtain ⟨hb, hbo⟩ := G.exclusion_box ha ho hma
  have hd : G.Blocks w a b (o-b) := by
    refine ⟨ha, hb, sub_nonneg.mpr hbo, ?_, hma.trans hmb.symm, hi⟩
    change a + b + (w - a - b) = w
    abel
  have hc := G.necessary32 hw hx hd hno
  rw [hh, hma, G.pair_comm a b] at hc
  change (3/2 : ℝ) * (∑ j, o j * (G.degree a j - 1/6)^2) ≤ _
  rw [second_moment, hcross, hmo]
  change G.pair b a / 2 - 1/9 / 2 + 2/3 / 24 ≤ _
  linarith

theorem variance_transfer {w x : ι → ℝ} (hw : mass w = 1) (hx : Half w x)
    (hreg : ∀ i, G.degree w i = 1/3) (hq : 1/50 < G.cost x) (i : ι)
    (hi : 9/800 ≤ G.outsideVariance w i) : G.Strict24 w x := by
  by_contra hn
  linarith only [G.variance34 hw hx hreg hn i, hq, hi]

end Erdos128Transfer.Graph
