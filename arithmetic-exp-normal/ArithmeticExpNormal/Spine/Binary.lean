import Mathlib

/-! The decoder consumes one digit at a time. Provider costs are separate. -/
namespace ArithmeticExpNormal
open Filter Topology
set_option autoImplicit false

namespace Binary

/-- Zero-based digit function. The zeroth digit follows the integer part. -/
def bit (P : ℕ → ℤ) (n : ℕ) : ℤ := P (n+1) - 2 * P n

def run (z : ℤ) (digit : ℕ → ℤ) : ℕ → ℤ
  | 0 => z
  | n+1 => 2 * run z digit n + digit n

theorem run_bit (P : ℕ → ℤ) (n : ℕ) : run (P 0) (bit P) n = P n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, bit]; ring

structure Correct (x : ℝ) (P : ℕ → ℤ) : Prop where
  start : P 0 = ⌊x⌋
  digits : ∀ n, bit P n = 0 ∨ bit P n = 1
  decode : ∀ n, run (P 0) (bit P) n = P n
  exactFloor : ∀ n : ℕ, P n = ⌊(2 : ℝ)^n * x⌋
  error : ∀ n : ℕ, 0 ≤ x - (P n : ℝ) / 2^n ∧
    x - (P n : ℝ) / 2^n < (1/2 : ℝ)^n
  limit : Tendsto (fun n : ℕ => (P n : ℝ) / 2^n) atTop (𝓝 x)

theorem eq_floor_iff (x : ℝ) (n : ℕ) (p : ℤ) :
    p = ⌊(2 : ℝ)^n * x⌋ ↔
    0 ≤ x - (p : ℝ) / 2^n ∧ x - (p : ℝ) / 2^n < (1/2 : ℝ)^n := by
  have hp : (0 : ℝ) < 2^n := by positivity
  rw [eq_comm, Int.floor_eq_iff, div_pow, one_pow, sub_nonneg,
    div_le_iff₀ hp, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem digit_bound {x : ℝ} {P : ℕ → ℤ}
    (h : ∀ n : ℕ, P n = ⌊(2 : ℝ)^n * x⌋) (n : ℕ) :
    bit P n = 0 ∨ bit P n = 1 := by
  obtain ⟨a,b⟩ := Int.floor_eq_iff.mp (h n).symm
  obtain ⟨c,d⟩ := Int.floor_eq_iff.mp (h (n+1)).symm
  rw [pow_succ] at c d
  have lo : (-1 : ℝ) < (bit P n : ℝ) := by
    unfold bit
    push_cast
    linarith
  have hi : (bit P n : ℝ) < 2 := by
    unfold bit
    push_cast
    linarith
  have lo' : (-1 : ℤ) < bit P n := by exact_mod_cast lo
  have hi' : bit P n < 2 := by exact_mod_cast hi
  omega

theorem BX01 {x : ℝ} {P : ℕ → ℤ} (h : ∀ n : ℕ, P n = ⌊(2 : ℝ)^n * x⌋) :
    Correct x P := by
  have err := fun n => (eq_floor_iff x n (P n)).mp (h n)
  refine ⟨by simpa using h 0, digit_bound h, run_bit P, h, err, ?_⟩
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto (fun n : ℕ => x - (P n : ℝ) / 2^n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (err n).1) (fun n => (err n).2.le)
  have ht' : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  simpa only [sub_sub_cancel, sub_zero] using ht'.sub he

theorem unique {x : ℝ} {P Q : ℕ → ℤ} (hP : Correct x P)
    (hQ : Correct x Q) : P = Q := by
  funext n
  exact (hP.exactFloor n).trans (hQ.exactFloor n).symm

def step (d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2, d; 0, 1]

theorem step_apply (d z : ℤ) :
    (step d).mulVec ![z, 1] = ![2*z+d, 1] := by
  ext i
  fin_cases i <;> simp [step, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def homogeneous (z : ℤ) (digit : ℕ → ℤ) : ℕ → (Fin 2 → ℤ)
  | 0 => ![z, 1]
  | n+1 => (step (digit n)).mulVec (homogeneous z digit n)

theorem homogeneous_eq (z : ℤ) (digit : ℕ → ℤ) (n : ℕ) :
    homogeneous z digit n = ![run z digit n, 1] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [homogeneous, ih, run, step_apply]

/-- At the same initial floor and length, a commuting scalar action
cannot distinguish 01 and 10. The observation can be arbitrary. -/
theorem BX02 {R : Type*} [CommMonoid R] (zeroBit oneBit seed : R) (observe : R → ℤ) :
    ¬ (observe (oneBit * (zeroBit * seed)) = 1 ∧
       observe (zeroBit * (oneBit * seed)) = 2) := by
  rintro ⟨h₁,h₂⟩
  rw [mul_left_comm] at h₁
  omega

theorem two_prefixes :
    ⌊Real.exp (-1)⌋ = 0 ∧ ⌊Real.exp (-(1/2))⌋ = 0 ∧
    ⌊4 * Real.exp (-1)⌋ = 1 ∧ ⌊4 * Real.exp (-(1/2))⌋ = 2 := by
  have ha : 1/4 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hb : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
  have hsq : Real.exp (-(1/2)) * Real.exp (-(1/2)) = Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hc : 1/2 < Real.exp (-(1/2)) := by
    nlinarith [Real.exp_pos (-(1/2))]
  have hd : Real.exp (-(1/2)) < 3/4 := by nlinarith
  simp only [Int.floor_eq_iff, Int.cast_zero, Int.cast_one, Int.cast_ofNat]
  constructor
  · constructor <;> linarith
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

/-- Realize both words on the scalar inputs used in the lower bound. -/
theorem witness_digits {P Q : ℕ → ℤ}
    (hp : Correct (Real.exp (-1)) P) (hq : Correct (Real.exp (-(1/2))) Q) :
    P 0 = Q 0 ∧ bit P 0 = 0 ∧ bit P 1 = 1 ∧ bit Q 0 = 1 ∧ bit Q 1 = 0 ∧
      P 2 = 1 ∧ Q 2 = 2 := by
  obtain ⟨u,v,w,z⟩ := two_prefixes
  have hp0 := hp.start.trans u
  have hq0 := hq.start.trans v
  have hp2 : P 2 = 1 := by rw [hp.exactFloor, show (2 : ℝ)^2 = 4 by norm_num, w]
  have hq2 : Q 2 = 2 := by rw [hq.exactFloor, show (2 : ℝ)^2 = 4 by norm_num, z]
  have hpbit : P 2 - 2 * P 1 = 0 ∨ P 2 - 2 * P 1 = 1 := hp.digits 1
  have hqbit : Q 2 - 2 * Q 1 = 0 ∨ Q 2 - 2 * Q 1 = 1 := hq.digits 1
  have hp1 : P 1 = 0 := by omega
  have hq1 : Q 1 = 1 := by omega
  norm_num [bit, hp0, hq0, hp1, hq1, hp2, hq2]

theorem scalar_obstruction {R : Type*} [CommMonoid R] (zeroBit oneBit seed : R)
    (observe : R → ℤ) {P Q : ℕ → ℤ}
    (hp : Correct (Real.exp (-1)) P) (hq : Correct (Real.exp (-(1/2))) Q) :
    ¬ (observe (oneBit * (zeroBit * seed)) = P 2 ∧
       observe (zeroBit * (oneBit * seed)) = Q 2) := by
  obtain ⟨_,_,_,_,_,hp2,hq2⟩ := witness_digits hp hq
  rw [hp2, hq2]
  exact BX02 zeroBit oneBit seed observe

end Binary
end ArithmeticExpNormal
