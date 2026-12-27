import Erdos128Transfer.Spine.Imports
import Mathlib.Algebra.Order.Pi

/-! Finite real capacities. An edge contributes once to cost and twice
to the symmetric bilinear form. -/
noncomputable section
open Finset
namespace Erdos128Transfer

variable {ι : Type*}

structure Graph (ι : Type*) where
  adj : ι → ι → ℝ
  bit : ∀ i j, adj i j = 0 ∨ adj i j = 1
  symm : ∀ i j, adj i j = adj j i
  triangle : ∀ i j k, adj i j * adj i k * adj j k = 0

def mass [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, v i

variable [Fintype ι]

theorem mass_add (x y : ι → ℝ) : mass (x+y) = mass x + mass y := by
  simp [mass, sum_add_distrib]

theorem mass_sub (x y : ι → ℝ) : mass (x-y) = mass x - mass y := by
  simp [mass, sum_sub_distrib]

theorem mass_smul (t : ℝ) (x : ι → ℝ) : mass (t • x) = t * mass x := by
  simp [mass, mul_sum]

namespace Graph
variable (G : Graph ι)

def degree (v : ι → ℝ) (i : ι) : ℝ := ∑ j, G.adj i j * v j
def part (v : ι → ℝ) (i : ι) : ι → ℝ := fun j => G.adj i j * v j
def pair (x y : ι → ℝ) : ℝ := ∑ i, x i * G.degree y i
def cost (x : ι → ℝ) : ℝ := G.pair x x / 2

theorem pair_sum (x y : ι → ℝ) :
    G.pair x y = ∑ i, ∑ j, G.adj i j * x i * y j := by
  unfold pair degree
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem pair_comm (x y : ι → ℝ) : G.pair x y = G.pair y x := by
  rw [pair_sum, pair_sum, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [G.symm j i]
  ring

theorem pair_add_left (x y z : ι → ℝ) :
    G.pair (x+y) z = G.pair x z + G.pair y z := by
  simp [pair, add_mul, sum_add_distrib]

theorem pair_sub_left (x y z : ι → ℝ) :
    G.pair (x-y) z = G.pair x z - G.pair y z := by
  simp [pair, sub_mul, sum_sub_distrib]

theorem pair_smul_left (a : ℝ) (x y : ι → ℝ) :
    G.pair (a • x) y = a * G.pair x y := by
  simp [pair, mul_assoc, mul_sum]

theorem pair_add_right (x y z : ι → ℝ) :
    G.pair x (y+z) = G.pair x y + G.pair x z := by
  rw [pair_comm, pair_add_left, G.pair_comm y x, G.pair_comm z x]

theorem pair_sub_right (x y z : ι → ℝ) :
    G.pair x (y-z) = G.pair x y - G.pair x z := by
  rw [pair_comm, pair_sub_left, G.pair_comm y x, G.pair_comm z x]

theorem pair_smul_right (x : ι → ℝ) (a : ℝ) (y : ι → ℝ) :
    G.pair x (a • y) = a * G.pair x y := by
  rw [pair_comm, pair_smul_left, G.pair_comm y x]

theorem cost_add (x y : ι → ℝ) :
    G.cost (x+y) = G.cost x + G.cost y + G.pair x y := by
  unfold cost
  rw [pair_add_left, pair_add_right, pair_add_right, G.pair_comm y x]
  ring

theorem cost_sub (x y : ι → ℝ) :
    G.cost (x-y) = G.cost x + G.cost y - G.pair x y := by
  unfold cost
  rw [pair_sub_left, pair_sub_right, pair_sub_right, G.pair_comm y x]
  ring

theorem cost_smul (a : ℝ) (x : ι → ℝ) :
    G.cost (a • x) = a ^ 2 * G.cost x := by
  unfold cost
  rw [pair_smul_left, pair_smul_right]
  ring

theorem part_mass (v : ι → ℝ) (i : ι) : mass (G.part v i) = G.degree v i := rfl

theorem part_box {v : ι → ℝ} (hv : 0 ≤ v) (i : ι) :
    0 ≤ G.part v i ∧ G.part v i ≤ v := by
  constructor
  · intro j
    change 0 ≤ G.adj i j * v j
    have hj : 0 ≤ v j := hv j
    rcases G.bit i j with h | h <;> simp [h, hj]
  · intro j
    change G.adj i j * v j ≤ v j
    have hj : 0 ≤ v j := hv j
    rcases G.bit i j with h | h <;> simp [h, hj]

theorem part_independent (v : ι → ℝ) (i : ι) : G.cost (G.part v i) = 0 := by
  suffices hh : G.pair (G.part v i) (G.part v i) = 0 by simp [cost, hh]
  rw [pair_sum]
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  change G.adj j k * (G.adj i j * v j) * (G.adj i k * v k) = 0
  linear_combination v j * v k * G.triangle i j k

theorem degree_nonneg {v : ι → ℝ} (hv : 0 ≤ v) (i : ι) : 0 ≤ G.degree v i :=
  sum_nonneg fun j _ => mul_nonneg (by rcases G.bit i j with h | h <;> simp [h]) (hv j)

theorem cost_nonneg {v : ι → ℝ} (hv : 0 ≤ v) : 0 ≤ G.cost v := by
  exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (hv i) (G.degree_nonneg hv i))
    (by norm_num)

theorem pair_le_max {x y : ι → ℝ} {u : ℝ} (hx : 0 ≤ x)
    (hu : ∀ j, G.degree y j ≤ u) : G.pair x y ≤ mass x * u := by
  unfold mass pair
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hx i)

/-- The maximum degree controls the entire residual cost. -/
theorem max_degree_envelope {b : ι → ℝ} (hb : 0 ≤ b) (i : ι)
    (hi : ∀ j, G.degree b j ≤ G.degree b i) :
    G.cost b ≤ (mass b - G.degree b i) * G.degree b i := by
  let n := G.part b i
  have hn : G.cost n = 0 := G.part_independent b i
  have hr : 0 ≤ b - n := sub_nonneg.mpr (G.part_box hb i).2
  have hq := G.cost_nonneg hr
  rw [cost_sub, hn, G.pair_comm b n] at hq
  have h := G.pair_le_max hr hi
  rw [pair_sub_left, mass_sub, show mass n = G.degree b i from rfl] at h
  unfold cost at hq ⊢
  linarith

end Graph
end Erdos128Transfer
