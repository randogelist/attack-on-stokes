import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Peng's Problem 3.4. The three definitions are the finite sums of the
Left to Solve statement. No statement placeholder is imported.
-/
noncomputable section

namespace OMA.S_arxiv_2606_27606

/-- `A = ∑_{1 ≤ n ≤ N} xₙ`. -/
def A (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, x n

/-- `E₃ = ∑_{1 ≤ n ≤ N} n³ xₙ²`. -/
def E3 (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 3 * x n ^ 2

/-- `C(x) = ∑_{1 ≤ a, b ≤ N} (a + b)(a² + ab + b²) x_a x_b x_{a+b}`. -/
def C (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
    ((a : ℝ) + b) * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2) * x a * x b * x (a + b)

end OMA.S_arxiv_2606_27606

namespace Peng
open Finset OMA.S_arxiv_2606_27606

def L : ℝ := 2002927 / 2000000

theorem L_pos : 0 < L := by unfold L; norm_num

def y (x : ℕ → ℝ) (i : ℕ) := (i : ℝ) * x i

def v (x : ℕ → ℝ) (i : ℕ) := (i : ℝ) * Real.sqrt i * x i

def ratio (a b : ℕ) := (b : ℝ) / a

def kernel (a b : ℕ) := ((a : ℝ) + b) * ((a : ℝ)^2 + (a : ℝ)*b + (b : ℝ)^2)

def edge (m h : ℝ → ℝ) (r : ℝ) :=
  Real.sqrt (h r * (m (1+r) - h (1+r)))

def charge (m h : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  edge m h (ratio a b) * x a * v x b * v x (a+b)

def reward (W : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  W (ratio a b) * y x a * y x b * y x (a+b)

def cost (m : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  m (ratio a b) * x a * (v x b)^2

def cubic (x : ℕ → ℝ) (a b : ℕ) := kernel a b * x a * x b * x (a+b)

theorem v_sq (x : ℕ → ℝ) (n : ℕ) :
    (v x n)^2 = (n : ℝ)^3 * (x n)^2 := by
  unfold v
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem energy (N : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ Icc 1 N, (v x i)^2 = E3 N x := by simp only [v_sq, E3]

theorem ratio_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 < ratio a b := by
  unfold ratio
  positivity

theorem ratio_add {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ratio a (a+b) = 1 + ratio a b := by
  unfold ratio
  rw [Nat.cast_add, add_div, div_self (by positivity)]

/-- Reindex the incoming terms of the shift. Based on @dzako's R1.H2 argument. -/
theorem shiftSum (N a : ℕ) (g x : ℕ → ℝ) (cut : ∀ n, N < n → x n = 0) :
    (∑ b ∈ Icc 1 N, g b * x (a+b)^2) =
    ∑ b ∈ Icc 1 N, (if a < b then g (b-a) else 0) * x b^2 := by
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [← sum_filter_of_ne (p := fun b => a+b ≤ N) (s := Icc 1 N)
    (f := fun b => g b * x (a+b)^2) (by
      intro b _ h
      by_contra! h'
      simp [cut _ h'] at h)]
  refine sum_bij' (fun b _ => a+b) (fun b _ => b-a) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    simp

def ValidSplit (m h : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → 0 ≤ h r ∧ h r ≤ m r ∧ (r ≤ 1 → h r = m r)

theorem pair_square {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (a b : ℝ) :
    2 * Real.sqrt (u*w) * a * b ≤ u * a^2 + w * b^2 := by
  rw [Real.sqrt_mul hu]
  have z := sq_nonneg (Real.sqrt u * a - Real.sqrt w * b)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hw] at z
  linarith only [z]

theorem shift_charge {m h : ℝ → ℝ} (hsplit : ValidSplit m h)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    {a : ℕ} (ha : 1 ≤ a) :
    2 * (∑ b ∈ Icc 1 N, charge m h x a b) ≤ ∑ b ∈ Icc 1 N, cost m x a b := by
  let g (b : ℕ) := m (ratio a (a+b)) - h (ratio a (a+b))
  have vc : ∀ i, N < i → v x i = 0 := by
    intro i hi
    simp [v, cut i hi]
  calc
    _ ≤ x a * ((∑ b ∈ Icc 1 N, h (ratio a b) * (v x b)^2) +
              ∑ b ∈ Icc 1 N, g b * (v x (a+b))^2) := by
      rw [← sum_add_distrib, mul_sum, mul_sum]
      refine sum_le_sum fun b hb => ?_
      have hp := ratio_pos ha (mem_Icc.mp hb).1
      have z := pair_square (hsplit _ hp).1
        (sub_nonneg.mpr (hsplit (1+ratio a b) (by linarith)).2.1) (v x b) (v x (a+b))
      dsimp [charge, edge, g]
      rw [ratio_add ha]
      linarith only [mul_le_mul_of_nonneg_left z (hx a)]
    _ = _ := by
      rw [shiftSum N a g _ vc, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      unfold cost
      split
      · rename_i hlt
        dsimp only [g]
        rw [Nat.add_sub_of_le hlt.le]
        ring
      · rename_i hle
        have small : ratio a b ≤ 1 := by
          apply (div_le_one (by positivity : 0 < (a:ℝ))).mpr
          exact_mod_cast le_of_not_gt hle
        rw [(hsplit _ (ratio_pos ha (mem_Icc.mp hb).1)).2.2 small]
        ring

end Peng
