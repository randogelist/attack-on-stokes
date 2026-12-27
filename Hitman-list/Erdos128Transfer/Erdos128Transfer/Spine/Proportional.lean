import Erdos128Transfer.Spine.Transfer

/-! The unsorted test after (33). Use a common selected and excluded
mass s. The choices p = s / mass a and r = s / pair o a are kept
as cross-multiplied identities to include the zero cases. -/
noncomputable section
open Finset
namespace Erdos128Transfer.Graph
variable {ι : Type*} [Fintype ι] (G : Graph ι)

def moment2 (o a : ι → ℝ) : ℝ := ∑ j, o j * (G.degree a j)^2

/-- An independent submass and two feasible proportionality factors. -/
structure Proportional (w a o : ι → ℝ) (p r : ℝ) : Prop where
  decompose : a + o = w
  ha : 0 ≤ a
  ho : 0 ≤ o
  independent : G.cost a = 0
  hp : 0 ≤ p
  hp1 : p ≤ 1
  hr : 0 ≤ r
  cap : r * mass a ≤ 1
  balanced : p * mass a = r * G.pair o a

theorem unsorted33 {w x a o : ι → ℝ} {p r : ℝ} (hw : mass w = 1)
    (hx : Half w x) (h : G.Proportional w a o p r) (hn : ¬ G.Strict24 w x) :
    p*r*G.moment2 o a ≤ p*G.pair o a - 2*G.cost x + (1/2-p*mass a)^2/4 := by
  let c : ι → ℝ := fun i => o i * G.degree a i
  have hc : 0 ≤ c := fun j => mul_nonneg (h.ho j) (G.degree_nonneg h.ha j)
  have he : r • c ≤ o := by
    intro i
    have hu : G.degree a i ≤ mass a := by
      exact sum_le_sum fun j _ => (G.part_box h.ha i).2 j
    have hh := (mul_le_mul_of_nonneg_left hu h.hr).trans h.cap
    change r * (o i * G.degree a i) ≤ o i
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ o i from h.ho i)]
  have hpa : p • a ≤ a := by
    intro i
    change p * a i ≤ a i
    exact (mul_le_mul_of_nonneg_right h.hp1 (show 0 ≤ a i from h.ha i)).trans_eq (one_mul _)
  have hd : G.Blocks w (p • a) (r • c) (w - (p • a + r • c)) := by
    constructor
    · intro i
      exact mul_nonneg h.hp (show 0 ≤ a i from h.ha i)
    · intro i
      exact mul_nonneg h.hr (show 0 ≤ c i from hc i)
    · exact sub_nonneg.mpr ((add_le_add hpa he).trans_eq h.decompose)
    · abel
    · rw [mass_smul, mass_smul]
      exact h.balanced
    · rw [cost_smul, h.independent, mul_zero]
  have hi : G.pair a a = 0 := by
    have hh := h.independent
    unfold cost at hh
    linarith
  have htot : G.pair a w = G.pair o a := by
    rw [← h.decompose, pair_add_right, hi, zero_add, pair_comm]
  have hc' : G.pair a c = G.moment2 o a := by
    rw [pair_comm]
    unfold pair moment2
    exact sum_congr rfl fun i _ => by dsimp [c]; ring
  have hh := G.necessary32 hw hx hd hn
  rw [pair_smul_left, pair_smul_right, pair_smul_left, mass_smul, hc', htot] at hh
  linarith only [hh]

theorem moment_transfer {w x a o : ι → ℝ} {p r : ℝ} (hw : mass w = 1)
    (hx : Half w x) (h : G.Proportional w a o p r)
    (hh : p*G.pair o a - 2*G.cost x + (1/2-p*mass a)^2/4 < p*r*G.moment2 o a) :
    G.Strict24 w x := by
  by_contra hn
  exact (not_lt_of_ge (G.unsorted33 hw hx h hn)) hh

end Erdos128Transfer.Graph
