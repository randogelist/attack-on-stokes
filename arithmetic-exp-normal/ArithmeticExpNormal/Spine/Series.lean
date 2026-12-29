import Mathlib

/-!
BX03–BX05. Independent integer reverse evaluation, a geometric tilt of
the positive scalar exponential series, and a signed binary readout.
-/
namespace ArithmeticExpNormal.Series

open Finset Filter
open scoped Topology
set_option autoImplicit false

variable {d : ℕ}

abbrev ZMat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
abbrev RMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Formula (4), with zero-based inputs and an arbitrary starting offset. -/
noncomputable def reverseEval (W : RMat d) (D : ℕ → RMat d) (q : ℕ → ℝ) :
    ℕ → ℕ → RMat d
  | _, 0 => 0
  | j, n+1 => (q j)⁻¹ • (D j + W * reverseEval W D q (j+1) n)

private theorem shift_index (j i : ℕ) : j + 1 + i = j + (i + 1) := by omega

/-- No commutation of W and the digit matrices D is needed. -/
theorem reverse_sum (W : RMat d) (D : ℕ → RMat d) (q : ℕ → ℝ) (j n : ℕ) :
    reverseEval W D q j n =
      ∑ k ∈ range n, (∏ i ∈ range (k+1), q (j+i))⁻¹ • (W^k * D (j+k)) := by
  induction n generalizing j with
  | zero => simp [reverseEval]
  | succ n ih =>
    rw [reverseEval, ih, Finset.mul_sum, smul_add, Finset.smul_sum]
    rw [Finset.sum_range_succ' (fun k =>
      (∏ i ∈ range (k+1), q (j+i))⁻¹ • (W^k * D (j+k))) n, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.prod_range_succ' (fun i => q (j+i)) (k+1), mul_inv_rev,
        mul_smul_comm, smul_smul, pow_succ', mul_assoc]
      simp only [Nat.add_zero, shift_index j]
    · simp

/-- At offset j evaluate the remaining n factors, starting at j+1. -/
def horner (A : ZMat d) (b : ℕ) : ℕ → ℕ → ZMat d × ℕ
  | _, 0 => (1, 1)
  | j, n+1 =>
    let z := horner A b (j+1) n
    let q := b * (j+1) * z.2
    (q • (1 : ZMat d) + A * z.1, q)

def entry (A : ZMat d) (b : ℕ) (i j : Fin d) (n : ℕ) : ℚ :=
  let z := horner A b 0 n
  (z.1 i j : ℚ) / (z.2 : ℚ)

def rowSize (A : ZMat d) (i : Fin d) : ℕ := ∑ j, (A i j).natAbs

def radius (A : ZMat d) (b : ℕ) : ℕ :=
  (Finset.univ.sup (rowSize A) + b - 1) / b

def approx (A : ZMat d) (b : ℕ) (i j : Fin d) (n : ℕ) : ℚ :=
  entry A b i j (4 * radius A b + n)

noncomputable def liftZ : ZMat d →+* RMat d :=
  (Int.castRingHom ℝ).mapMatrix

noncomputable def scaled (A : ZMat d) (b : ℕ) : RMat d :=
  (b : ℝ)⁻¹ • liftZ A

noncomputable def target (A : ZMat d) (b : ℕ) (i j : Fin d) : ℝ :=
  NormedSpace.exp (scaled A b) i j

noncomputable def normalized (A : ZMat d) (b j n : ℕ) : RMat d :=
  ((horner A b j n).2 : ℝ)⁻¹ • liftZ (horner A b j n).1

noncomputable def term (B : RMat d) (n : ℕ) : RMat d :=
  (n.factorial : ℝ)⁻¹ • B ^ n

theorem denom_pos (A : ZMat d) (b : ℕ) (hb : 0 < b) (j n : ℕ) :
    0 < (horner A b j n).2 := by
  induction n generalizing j with
  | zero => simp [horner]
  | succ n ih =>
    simp only [horner]
    exact Nat.mul_pos (Nat.mul_pos hb (Nat.succ_pos j)) (ih (j+1))

private theorem normalized_step (A : ZMat d) (b : ℕ) (hb : 0 < b) (j n : ℕ) :
    normalized A b j (n+1) =
      1 + ((j+1 : ℕ) : ℝ)⁻¹ • (scaled A b * normalized A b (j+1) n) := by
  have hp : (↑(b * (j+1) * (horner A b (j+1) n).2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.mul_pos (Nat.mul_pos hb (Nat.succ_pos j)) (denom_pos A b hb (j+1) n)).ne'
  simp only [normalized, horner, map_add, map_nsmul, map_one, map_mul, smul_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hp]
  unfold scaled
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 2
  simp only [Nat.cast_mul, mul_inv_rev]
  ring

private theorem term_step (B Y : RMat d) (j : ℕ) :
    term B j * (1 + ((j+1 : ℕ) : ℝ)⁻¹ • (B * Y)) =
      term B j + term B (j+1) * Y := by
  rw [mul_add, mul_one]
  unfold term
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← pow_succ,
    smul_mul_assoc, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, smul_smul]
  rw [mul_comm ((↑(j+1 : ℕ) : ℝ)⁻¹) ((j.factorial : ℝ)⁻¹)]

private theorem horner_sum (A : ZMat d) (b : ℕ) (hb : 0 < b) (j n : ℕ) :
    term (scaled A b) j * normalized A b j n =
      ∑ k ∈ range (n+1), term (scaled A b) (j+k) := by
  induction n generalizing j with
  | zero => simp [normalized, horner]
  | succ n ih =>
    rw [normalized_step A b hb, term_step, ih]
    rw [Finset.sum_range_succ' (fun k => term (scaled A b) (j+k)) (n+1)]
    simp only [Nat.add_zero, shift_index j]
    exact add_comm _ _

/-- BX03. Exact equality between the rational computation and the Taylor sum. -/
theorem BX03 (A : ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b) (n : ℕ) :
    (entry A b i j n : ℝ) = ∑ k ∈ range (n+1), term (scaled A b) k i j := by
  have h : normalized A b 0 n = ∑ k ∈ range (n+1), term (scaled A b) k := by
    simpa [term] using horner_sum A b hb 0 n
  calc
    (entry A b i j n : ℝ) = normalized A b 0 n i j := by
      simp only [entry, normalized, Matrix.smul_apply, smul_eq_mul, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_natCast]
      change ((horner A b 0 n).1 i j : ℝ) / _ =
        _ * ((horner A b 0 n).1 i j : ℝ)
      rw [div_eq_mul_inv, mul_comm]
    _ = _ := by rw [h, Matrix.sum_apply]

/-- Entrywise series interface, supplied below by Mathlib. -/
def AnalyticInput (A : ZMat d) (b : ℕ) (i j : Fin d) : Prop :=
  HasSum (fun k => term (scaled A b) k i j) (target A b i j)

open scoped Matrix.Norms.Operator in
theorem analyticInput (A : ZMat d) (b : ℕ) (i j : Fin d) : AnalyticInput A b i j := by
  have h : HasSum (fun k => term (scaled A b) k) (NormedSpace.exp (scaled A b)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (scaled A b)
  have hc : Continuous (Matrix.entryAddMonoidHom ℝ i j : RMat d → ℝ) := by
    change Continuous (fun X : RMat d => X i j)
    exact (continuous_id : Continuous (id : RMat d → RMat d)).matrix_elem i j
  exact h.map (Matrix.entryAddMonoidHom ℝ i j) hc

private theorem row_le (A : ZMat d) (b : ℕ) (hb : 0 < b) (i : Fin d) :
    rowSize A i ≤ b * radius A b := by
  let m := Finset.univ.sup (rowSize A)
  have hi : rowSize A i ≤ m := Finset.le_sup (f := rowSize A) (Finset.mem_univ i)
  have hdiv := Nat.mod_add_div (m + b - 1) b
  have hmod := Nat.mod_lt (m + b - 1) hb
  change rowSize A i ≤ b * ((m + b - 1) / b)
  omega

theorem abs_row (A : ZMat d) (b : ℕ) (hb : 0 < b) (i : Fin d) :
    ∑ j, |scaled A b i j| ≤ (radius A b : ℝ) := by
  have hrow : (rowSize A i : ℝ) ≤ (b : ℝ) * (radius A b : ℝ) := by
    exact_mod_cast row_le A b hb i
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb
  calc
    ∑ j, |scaled A b i j| = (b : ℝ)⁻¹ * (rowSize A i : ℝ) := by
      unfold rowSize
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change |(b : ℝ)⁻¹ * (A i j : ℝ)| = _
      rw [abs_mul, abs_inv, abs_of_pos hpos, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ _ := by
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hrow)

private theorem abs_pow_entry (B : RMat d) (c : ℕ)
    (hB : ∀ i, ∑ j, |B i j| ≤ (c : ℝ)) (n : ℕ) (i j : Fin d) :
    |(B ^ n) i j| ≤ (c : ℝ) ^ n := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k, |B i k * (B ^ n) k j| ≤ ∑ k, |B i k| * (c : ℝ) ^ n := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih k) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, pow_succ' (c : ℝ)]
        exact mul_le_mul_of_nonneg_right (hB i) (by positivity)

private theorem abs_term (A : ZMat d) (b : ℕ) (hb : 0 < b) (i j : Fin d) (n : ℕ) :
    |term (scaled A b) n i j| ≤ (radius A b : ℝ) ^ n / n.factorial := by
  rw [term, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_pow_entry _ _ (abs_row A b hb) n i j) (by positivity)

/-- Moving the base from c to 2c pays the geometric tail factor. -/
private theorem tilt {N k : ℕ} (h : N ≤ k) (c : ℕ) :
    (c : ℝ) ^ k / k.factorial ≤
      (1/2 : ℝ) ^ N * ((2 * (c : ℝ)) ^ k / k.factorial) := by
  calc
    _ = (1/2 : ℝ) ^ k * ((2 * (c : ℝ)) ^ k / k.factorial) := by
      rw [← mul_div_assoc, ← mul_pow, ← mul_assoc]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)

private theorem exp_budget (c n : ℕ) :
    (1/2 : ℝ)^(4*c+n) * Real.exp (2 * (c : ℝ)) ≤ (1/2 : ℝ)^n := by
  have h : Real.exp (2 * (c : ℝ)) ≤ (2 : ℝ) ^ (4*c) := by
    calc
      _ = Real.exp 1 ^ (2*c) := by
        rw [← Real.exp_nat_mul]
        simp
      _ ≤ (2^2 : ℝ) ^ (2*c) := by
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
      _ = _ := by rw [← pow_mul, show 2*(2*c) = 4*c by omega]
  calc
    _ ≤ (1/2 : ℝ)^(4*c+n) * (2 : ℝ) ^ (4*c) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [pow_add, mul_right_comm, ← mul_pow]
      norm_num

theorem partial_bound (f : ℕ → ℝ) (c n : ℕ)
    (hf : ∀ k, |f k| ≤ (c : ℝ)^k / k.factorial) (m : ℕ)
    (hm : 4*c+n+1 ≤ m) :
    |(∑ k ∈ range (4*c+n+1), f k) - ∑ k ∈ range m, f k| ≤ (1/2 : ℝ)^n := by
  let g : ℕ → ℝ := fun k => (2 * (c : ℝ)) ^ k / k.factorial
  let R : ℝ := (1/2 : ℝ) ^ (4*c+n)
  have hr : 0 ≤ R := by unfold R; positivity
  have h : |(∑ k ∈ range (4*c+n+1), f k) - ∑ k ∈ range m, f k| ≤
      R * ∑ k ∈ range m, g k := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [sub_self, abs_zero]
      exact mul_nonneg hr (Finset.sum_nonneg fun k _ => by unfold g; positivity)
    | succ k hk ih =>
      rw [Finset.sum_range_succ f k, Finset.sum_range_succ g k, sub_add_eq_sub_sub, mul_add]
      have triangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
        simpa using abs_sub_le a 0 b
      refine (triangle _ _).trans (add_le_add ih ?_)
      exact (hf k).trans (tilt (N := 4*c+n) (by omega) c)
  exact h.trans ((mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg
    (x := 2 * (c : ℝ)) (by positivity) m) hr).trans (exp_budget c n))

/-- BX04. Total at n = 0 as well. The series interface is proved by analyticInput. -/
theorem BX04 (A : ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b)
    (h : AnalyticInput A b i j) (n : ℕ) :
    |(approx A b i j n : ℝ) - target A b i j| ≤ (1/2 : ℝ)^n := by
  unfold approx
  rw [BX03 A b i j hb]
  let f : ℕ → ℝ := fun k => term (scaled A b) k i j
  have ht : Tendsto (fun m => ∑ k ∈ range m, f k) atTop (𝓝 (target A b i j)) :=
    (show HasSum f (target A b i j) from h).tendsto_sum_nat
  have hc : Tendsto (fun _ : ℕ => ∑ k ∈ range (4 * radius A b + n + 1), f k)
      atTop (𝓝 (∑ k ∈ range (4 * radius A b + n + 1), f k)) := tendsto_const_nhds
  apply le_of_tendsto (hc.sub ht).abs
  filter_upwards [eventually_ge_atTop (4 * radius A b + n + 1)] with m hm
  exact partial_bound f (radius A b) n (abs_term A b hb i j) m hm

theorem error (A : ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b) (n : ℕ) :
    |(approx A b i j n : ℝ) - target A b i j| ≤ (1/2 : ℝ)^n :=
  BX04 A b i j hb (analyticInput A b i j) n

/-- The arithmetic floor is taken on rationals, including at a tie. -/
def signed (A : ZMat d) (b : ℕ) (i j : Fin d) (n : ℕ) : ℤ :=
  ⌊(2 : ℚ)^n * approx A b i j (n+3) + 1/2⌋

def signedDigit (A : ZMat d) (b : ℕ) (i j : Fin d) (n : ℕ) : ℤ :=
  signed A b i j (n+1) - 2 * signed A b i j n

theorem signed_error (A : ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b) (n : ℕ) :
    |(signed A b i j n : ℝ) - 2^n * target A b i j| ≤ 5/8 := by
  let y : ℝ := 2^n * (approx A b i j (n+3) : ℝ)
  have he : |y - 2^n * target A b i j| ≤ 1/8 := by
    unfold y
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n)]
    refine (mul_le_mul_of_nonneg_left (error A b i j hb (n+3))
      (by positivity : 0 ≤ (2 : ℝ)^n)).trans ?_
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have hr : signed A b i j n = ⌊y + 1/2⌋ := by
    unfold signed y
    rw [← Rat.floor_cast (α := ℝ)]
    congr 1
    push_cast <;> rfl
  rw [hr]
  have hl := Int.floor_le (y + 1/2)
  have hu := Int.lt_floor_add_one (y + 1/2)
  obtain ⟨hl',hu'⟩ := abs_le.mp he
  rw [abs_le]
  constructor <;> linarith

/-- BX05. Every signed digit lies in {-1,0,1}. -/
theorem BX05 (A : ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b) (n : ℕ) :
    signedDigit A b i j n = -1 ∨ signedDigit A b i j n = 0 ∨
      signedDigit A b i j n = 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (signed_error A b i j hb n)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (signed_error A b i j hb (n+1))
  rw [pow_succ] at h₃ h₄
  have hv : (-2 : ℝ) < (signedDigit A b i j n : ℝ) ∧ (signedDigit A b i j n : ℝ) < 2 := by
    unfold signedDigit
    push_cast
    constructor <;> linarith
  have hz : (-2 : ℤ) < signedDigit A b i j n ∧ signedDigit A b i j n < 2 := by
    exact_mod_cast hv
  omega

theorem signed_limit (A : ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (signed A b i j n : ℝ) / 2^n)
      atTop (𝓝 (target A b i j)) := by
  have hg : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzero : Tendsto (fun n : ℕ => (5/8 : ℝ) * (1/2)^n) atTop (𝓝 0) := by
    simpa using hg.const_mul (5/8 : ℝ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero
  rw [Real.dist_eq]
  have hp : (0 : ℝ) < 2^n := by positivity
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_pow, one_pow, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (signed_error A b i j hb n) hp.le

end ArithmeticExpNormal.Series
