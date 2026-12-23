import Mathlib
import URHConditional.Spine.Grid

set_option autoImplicit false

namespace FRONTIER10B.C07

open Finset

variable {k : ℕ}

def cayley (b x : ℚ) : ℚ := (x-b)/(x+b)
def H (i l : Fin k) : ℚ := 1 / (1 + (i.val : ℚ) + (l.val : ℚ))
def gram (x : Fin k → ℚ) : ℚ := ∑ i, ∑ l, x i * x l * H i l
def lenSq (x : Fin k → ℚ) : ℚ := ∑ i, x i ^ 2
def iterate (b : ℚ) (s v : Fin k → ℚ) (j : ℕ) (i : Fin k) : ℚ :=
  cayley b (s i) ^ j * v i
def direction (b : ℚ) (s v : Fin k → ℚ) (j : ℕ) (i : Fin k) : ℚ :=
  iterate b s v j i / (s i + b)

/-- Quadratic form of the principal submatrix on 0,11,...,11(k-1).
Here s i is the actual sample at 11*i. Diagonal cost is included once. -/
def stride (m : ℕ) (s z : Fin k → ℚ) : ℚ :=
  (∑ i, ∑ l, z i * z l * ((s i+s l) * H i l / 11)) + lenSq z / (m : ℚ)^2

theorem stride_denominator (i l : Fin k) :
    H i l / 11 = 1 / (11 + 11 * (i.val : ℚ) + 11 * (l.val : ℚ)) := by
  unfold H
  field_simp
  <;> ring

theorem pair (a c b x y h : ℚ) (ha : a+b ≠ 0) (hc : c+b ≠ 0) :
    22*b * (x/(a+b) * (y/(c+b)) * ((a+c)*h/11)) =
      x*y*h - (cayley b a*x) * (cayley b c*y) * h := by
  unfold cayley
  field_simp
  <;> ring

theorem step (m : ℕ) (b : ℚ) (s v : Fin k → ℚ) (hs : ∀ i, s i+b ≠ 0)
    (j : ℕ) :
    22*b * stride m s (direction b s v j) =
      gram (iterate b s v j) - gram (iterate b s v (j+1)) +
      (22*b / (m : ℚ)^2) * lenSq (direction b s v j) := by
  unfold stride
  rw [mul_add]
  congr 1
  · unfold gram
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl ?_
    intro l _
    unfold direction
    rw [pair _ _ _ _ _ _ (hs i) (hs l)]
    unfold iterate
    simp only [pow_succ]
    ring
  · ring

def cost (m p : ℕ) (b : ℚ) (s v : Fin k → ℚ) : ℚ :=
  (22*b / (m : ℚ)^2) * ∑ j ∈ range p, lenSq (direction b s v j)

theorem telescope (m p : ℕ) (b : ℚ) (s v : Fin k → ℚ) (hs : ∀ i, s i+b ≠ 0) :
    22*b * (∑ j ∈ range p, stride m s (direction b s v j)) =
      gram v - gram (iterate b s v p) + cost m p b s v := by
  induction p with
  | zero =>
    have h0 : iterate b s v 0 = v := by funext i; simp [iterate]
    simp [h0, cost]
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih, step m b s v hs]
    unfold cost
    rw [Finset.sum_range_succ]
    ring

def moment (x : Fin k → ℚ) (l : Fin k) : ℚ := ∑ i, x i * H l i
def weight (p : ℕ) (b : ℚ) (s : Fin k → ℚ) (i : Fin k) : ℚ :=
  cayley b (s i) ^ p / ((i.val : ℚ)+1)
def energy (p : ℕ) (b : ℚ) (s v : Fin k → ℚ) : ℚ :=
  ∑ i, v i * weight p b s i

theorem solveEnergy (p : ℕ) (b : ℚ) (s v : Fin k → ℚ)
    (solve : ∀ i, moment v i = weight p b s i) :
    gram v = energy p b s v := by
  unfold gram energy
  refine sum_congr rfl ?_
  intro i _
  rw [← solve i]
  unfold moment
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro l _
  ring

def mean (x : Fin k → ℚ) : ℚ := ∑ i, x i / ((i.val : ℚ)+1)

private def part (S : Finset (Fin k)) (x : Fin k → ℚ) : ℚ :=
  ∑ i ∈ S, ∑ l ∈ S, x i * x l * H i l

private def remVec (x : Fin k → ℚ) (a i : Fin k) : ℚ :=
  x i * ((i.val : ℚ) - a.val) / (1 + (a.val : ℚ) + i.val)

private theorem split_part (S : Finset (Fin k)) (x : Fin k → ℚ) (a : Fin k) :
    part S x = (1 + 2 * (a.val : ℚ)) *
      (∑ i ∈ S, x i * H a i)^2 + part S (remVec x a) := by
  unfold part
  rw [pow_two, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl ?_
  intro l _
  unfold H remVec
  field_simp
  <;> ring

private theorem part_nonneg (S : Finset (Fin k)) (x : Fin k → ℚ) : 0 ≤ part S x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [part]
  | @insert a S ha ih =>
    have hz : remVec x a a = 0 := by simp [remVec]
    have hr : part (insert a S) (remVec x a) = part S (remVec x a) := by
      simp [part, Finset.sum_insert, ha, hz]
    rw [split_part _ _ a, hr]
    exact add_nonneg (by positivity) (ih _)

/-- The first Cauchy pivot gives the mean-square bound over the rationals. -/
theorem mean_sq_le_gram (x : Fin k → ℚ) : mean x ^ 2 ≤ gram x := by
  by_cases hk : 0 < k
  · let a : Fin k := ⟨0,hk⟩
    have hm : (∑ i, x i * H a i) = mean x := by
      unfold mean
      refine sum_congr rfl ?_
      intro i _
      simp [H, a, add_comm, div_eq_mul_inv]
    change _ ≤ part univ x
    rw [split_part _ _ a, hm]
    have ha : a.val = 0 := rfl
    simp only [ha, Nat.cast_zero, mul_zero, add_zero, one_mul]
    exact le_add_of_nonneg_right (part_nonneg univ (remVec x a))
  · have hk' : k = 0 := by omega
    subst k
    simp [mean, gram]

theorem lastMean (p : ℕ) (b : ℚ) (s v : Fin k → ℚ) :
    mean (iterate b s v p) = energy p b s v := by
  unfold mean energy
  refine sum_congr rfl ?_
  intro i _
  unfold iterate weight
  ring

theorem extract (m p : ℕ) (b : ℚ) (s v : Fin k → ℚ)
    (hb : 0 < b) (hs : ∀ i, s i+b ≠ 0)
    (negative : gram v - gram (iterate b s v p) + cost m p b s v < 0) :
    ∃ j < p, stride m s (direction b s v j) < 0 := by
  rw [← telescope m p b s v hs] at negative
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg (by positivity : 0 ≤ 22*b)
    (Finset.sum_nonneg fun j hj => hn j (mem_range.mp hj)))) negative

theorem scaleStride (m : ℕ) (s z : Fin k → ℚ) (t : ℚ) :
    stride m s (fun i => t * z i) = t^2 * stride m s z := by
  unfold stride lenSq
  rw [mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    refine sum_congr rfl ?_
    intro i _
    refine sum_congr rfl ?_
    intro l _
    ring
  · rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    ring

theorem clearDenominators (m : ℕ) (s z : Fin k → ℚ) (h : stride m s z < 0) :
    ∃ w : Fin k → ℤ, stride m s (fun i => (w i : ℚ)) < 0 := by
  let d : ℕ := ∏ i, (z i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (z i).den_pos
  have hw (i : Fin k) : ∃ t : ℤ, (t : ℚ) = (d : ℚ) * z i := by
    have hh : (z i).den ∣ d := Finset.dvd_prod_of_mem (fun j : Fin k => (z j).den) (mem_univ i)
    obtain ⟨r, hr⟩ := hh
    refine ⟨(r : ℤ) * (z i).num, ?_⟩
    rw [hr, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have hp : (0 : ℚ) < ((z i).den : ℚ) := by exact_mod_cast (z i).den_pos
    have hn := Rat.num_div_den (z i)
    have hnum := (div_eq_iff hp.ne').mp hn
    rw [hnum]
    ring
  choose w hwCast using hw
  refine ⟨w, ?_⟩
  have hw' : (fun i => (w i : ℚ)) = fun i => (d : ℚ) * z i := funext hwCast
  rw [hw', scaleStride]
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast hd
  exact mul_neg_of_pos_of_neg (pow_pos hdQ 2) h

/-- Negative integer witness on the actual stride of a supplied row. -/
theorem integerWitness (m p : ℕ) (b : ℚ) (h : ℕ → ℚ) (v : Fin k → ℚ)
    (hb : 0 < b) (fits : 11*(k-1) < m)
    (hs : ∀ i : Fin k, h (11*i.val)+b ≠ 0)
    (negative : gram v - gram (iterate b (fun i => h (11*i.val)) v p) +
      cost m p b (fun i => h (11*i.val)) v < 0) :
    (∀ i : Fin k, 11*i.val < m) ∧
    ∃ w : Fin k → ℤ, stride m (fun i => h (11*i.val)) (fun i => (w i : ℚ)) < 0 := by
  refine ⟨fun i => by omega, ?_⟩
  obtain ⟨j, _, hj⟩ := extract m p b (fun i => h (11*i.val)) v hb hs negative
  exact clearDenominators _ _ _ hj

/-- The linear system may be solved by any method. Only its finite equations
are checked. No inverse formula, integral inequality or Legendre table is assumed. -/
theorem negative_of_gap (m p : ℕ) (b : ℚ) (s v : Fin k → ℚ)
    (solve : ∀ i, moment v i = weight p b s i)
    (gap : cost m p b s v < energy p b s v ^ 2 - energy p b s v) :
    gram v - gram (iterate b s v p) + cost m p b s v < 0 := by
  have hh := mean_sq_le_gram (iterate b s v p)
  rw [lastMean] at hh
  rw [solveEnergy _ _ _ _ solve]
  linarith

theorem integer_of_gap (m p : ℕ) (b : ℚ) (s v : Fin k → ℚ)
    (hb : 0 < b) (hs : ∀ i, s i+b ≠ 0)
    (solve : ∀ i, moment v i = weight p b s i)
    (gap : cost m p b s v < energy p b s v ^ 2 - energy p b s v) :
    ∃ w : Fin k → ℤ, stride m s (fun i => (w i : ℚ)) < 0 := by
  obtain ⟨j, _, hj⟩ := extract m p b s v hb hs (negative_of_gap m p b s v solve gap)
  exact clearDenominators _ _ _ hj

open URHConditional

def row (c : Code) (m k : ℕ) (i : Fin k) : ℚ := sample c m (11*i.val)

theorem stride_grid (c : Code) (m : ℕ) (z : Fin k → ℚ) :
    (∑ i, ∑ l, z i * z l * grid c m (11*i.val) (11*l.val)) =
    stride m (row c m k) z := by
  have he (i l : Fin k) :
      grid c m (11*i.val) (11*l.val) =
      (row c m k i + row c m k l) * H i l / 11 +
        (if i = l then ((m : ℚ)⁻¹)^2 else 0) := by
    have e : 11*i.val = 11*l.val ↔ i = l := by omega
    unfold grid row
    simp only [e]
    rw [mul_div_assoc _ (H i l) 11, stride_denominator]
    push_cast
    ring
  simp only [he, mul_add, Finset.sum_add_distrib]
  unfold stride lenSq
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, div_eq_mul_inv, inv_pow, pow_two (z i)]
  · intro l _ hli
    rw [if_neg (Ne.symm hli), mul_zero]
  · simp

theorem stride_nonneg_of_pass (c : Code) (m : ℕ) (z : Fin k → ℚ)
    (fits : 11*(k-1) < m) (hp : Pass c m) : 0 ≤ stride m (row c m k) z := by
  obtain ⟨_,L,D,_,_,hD,hg⟩ := hp
  let f : Fin k → Fin m := fun i => ⟨11*i.val, by omega⟩
  rw [← stride_grid]
  have he (i l : Fin k) :
      grid c m (11*i.val) (11*l.val) = ∑ t, D t * L (f i) t * L (f l) t :=
    hg (f i) (f l)
  have he' : (∑ i, ∑ l, z i * z l * grid c m (11*i.val) (11*l.val)) =
      ∑ t, D t * (∑ i, z i * L (f i) t)^2 := by
    simp only [he, pow_two, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl ?_
    intro i _
    conv_lhs => rw [Finset.sum_comm]
    refine sum_congr rfl ?_
    intro t _
    refine sum_congr rfl ?_
    intro l _
    ring
  rw [he']
  exact Finset.sum_nonneg fun t _ => mul_nonneg (hD t).le (sq_nonneg _)

/-- The witness is stored at the stride indices. All other coordinates are zero. -/
theorem witness_and_not_pass (c : Code) (m p : ℕ) (b : ℚ) (v : Fin k → ℚ)
    (fits : 11*(k-1) < m) (hb : 0 < b) (hs : ∀ i, row c m k i+b ≠ 0)
    (solve : ∀ i, moment v i = weight p b (row c m k) i)
    (gap : cost m p b (row c m k) v <
      energy p b (row c m k) v ^ 2 - energy p b (row c m k) v) :
    (∃ w : Fin k → ℤ, stride m (row c m k) (fun i => (w i : ℚ)) < 0) ∧
      ¬ Pass c m := by
  obtain ⟨w, hw⟩ := integer_of_gap m p b (row c m k) v hb hs solve gap
  exact ⟨⟨w,hw⟩, fun hp => (not_lt_of_ge (stride_nonneg_of_pass c m _ fits hp)) hw⟩

end FRONTIER10B.C07
