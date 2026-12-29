import ArithmeticExpNormal.Spine.Search
import ArithmeticExpNormal.Spine.Irrational

/-! The scalar shortcut in BX06. The running numerator needs no powers. -/
namespace ArithmeticExpNormal.Scalar
open Filter Finset Topology
set_option autoImplicit false

def pair (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 =>
    let z := pair b n
    let q := b * (n+1)
    (q * z.1 + 1, q * z.2)

def num (b n : ℕ) : ℕ := (pair b n).1
def den (b n : ℕ) : ℕ := (pair b n).2

theorem num_step (b n : ℕ) :
    num b (n+1) = b * (n+1) * num b n + 1 := rfl

theorem den_step (b n : ℕ) :
    den b (n+1) = b * (n+1) * den b n := rfl

theorem den_eq (b n : ℕ) : den b n = b^n * n.factorial := by
  induction n with
  | zero => simp [den, pair]
  | succ n ih =>
    rw [den_step, ih, Nat.factorial_succ, pow_succ]
    ring

theorem den_pos {b : ℕ} (hb : 0 < b) (n : ℕ) : 0 < den b n := by
  rw [den_eq]
  exact Nat.mul_pos (pow_pos hb _) (Nat.factorial_pos n)

private theorem unit_term {b : ℕ} (hb : 0 < b) (n : ℕ) :
    (den b n : ℝ) * ((1 / (b : ℝ))^n / (n.factorial : ℝ)) = 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [den_eq, Nat.cast_mul, Nat.cast_pow, div_pow, one_pow]
  field_simp

theorem scaled_sum {b : ℕ} (hb : 0 < b) (n : ℕ) :
    (num b n : ℝ) = (den b n : ℝ) *
      ∑ i ∈ range (n+1), (1 / (b : ℝ))^i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [num, den, pair]
  | succ n ih =>
    rw [num_step, Finset.sum_range_succ _ (n+1), mul_add (den b (n+1) : ℝ),
      unit_term hb (n+1), den_step]
    push_cast
    rw [ih]
    ring

private theorem small_remainder {b n : ℕ} (hb : 0 < b) (hn : 0 < n) :
    (den b n : ℝ) * ((1/(b:ℝ))^(n+1) * (((n+1:ℕ):ℝ)+1) /
      (((n+1).factorial : ℝ) * ((n+1:ℕ):ℝ))) < 1 := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₀ : (0 : ℝ) < b := by linarith
  have hx : 1 / (b : ℝ) ≤ 1 := (div_le_iff₀ h₀).mpr (by linarith)
  calc
    _ = ((den b n : ℝ) * ((1 / (b : ℝ))^n / (n.factorial : ℝ))) *
        ((1 / (b : ℝ)) * ((n:ℝ)+2) / ((n:ℝ)+1)^2) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp <;> ring
    _ < 1 := by
      rw [unit_term hb n, one_mul, div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ (n:ℝ)+2 by positivity)]

theorem scaled_bounds {b n : ℕ} (hb : 0 < b) (hn : 0 < n) :
    (num b n : ℝ) ≤ (den b n : ℝ) * Real.exp (1 / (b : ℝ)) ∧
    (den b n : ℝ) * Real.exp (1 / (b : ℝ)) < (num b n : ℝ) + 1 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h₀ : (0 : ℝ) < b := by linarith
  have hx : 1 / (b : ℝ) ≤ 1 := (div_le_iff₀ h₀).mpr (by linarith)
  have hx₀ : (0 : ℝ) ≤ 1 / b := by positivity
  rw [scaled_sum hb n]
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx₀ _) (by positivity)
  · have h := mul_le_mul_of_nonneg_left
      (Real.exp_bound' (n := n+1) hx₀ hx (Nat.succ_pos n)) (Nat.cast_nonneg (α := ℝ) (den b n))
    rw [mul_add] at h
    exact h.trans_lt (add_lt_add_right (small_remainder hb hn) _)

theorem BX06 (b n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    ⌊(den b n : ℝ) * Real.exp (1 / (b : ℝ))⌋ = (num b n : ℤ) := by
  apply Int.floor_eq_iff.mpr
  simpa only [Int.cast_natCast] using scaled_bounds hb hn

def lo (b t : ℕ) : ℚ := num b (t+1) / (den b (t+1) : ℚ)
def hi (b t : ℕ) : ℚ := lo b t + 1 / (den b (t+1) : ℚ)

theorem endpoints {b : ℕ} (hb : 0 < b) (t : ℕ) :
    0 < (lo b t : ℝ) ∧ (lo b t : ℝ) ≤ Real.exp (1/(b:ℝ)) ∧
    Real.exp (1/(b:ℝ)) ≤ (hi b t : ℝ) ∧
    (hi b t : ℝ) - (lo b t : ℝ) ≤ (1/2 : ℝ)^t := by
  have hd' : (2:ℕ)^t ≤ den b (t+1) := by
    induction t with
    | zero => simpa using (show 1 ≤ den b 1 from den_pos hb 1)
    | succ t ih =>
      rw [pow_succ', den_step b (t+1)]
      exact Nat.mul_le_mul (by nlinarith [Nat.succ_le_of_lt hb]) ih
  have hd : (0 : ℝ) < den b (t+1) := by exact_mod_cast den_pos hb (t+1)
  have hn : (0 : ℝ) < num b (t+1) := by
    rw [num_step]
    positivity
  have hcast : (2:ℝ)^t ≤ den b (t+1) := by exact_mod_cast hd'
  obtain ⟨hl,hu⟩ := scaled_bounds hb (Nat.succ_pos t)
  unfold hi lo
  push_cast
  refine ⟨by positivity, (div_le_iff₀ hd).mpr (by linarith), ?_, ?_⟩
  · rw [← add_div, le_div_iff₀ hd]
    linarith
  · rw [add_sub_cancel_left, div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) hcast

theorem limits {b : ℕ} (hb : 0 < b) :
    Tendsto (fun t => (lo b t : ℝ)) atTop (𝓝 (Real.exp (1/(b:ℝ)))) ∧
    Tendsto (fun t => (hi b t : ℝ)) atTop (𝓝 (Real.exp (1/(b:ℝ)))) := by
  have hg : Tendsto (fun t : ℕ => (1/2 : ℝ)^t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  constructor <;> apply Metric.tendsto_nhds.mpr <;> intro ε he
  · filter_upwards [hg.eventually (gt_mem_nhds he)] with t ht
    obtain ⟨_,hl,hu,hw⟩ := endpoints hb t
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · filter_upwards [hg.eventually (gt_mem_nhds he)] with t ht
    obtain ⟨_,hl,hu,hw⟩ := endpoints hb t
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

def scalarBoxes (b : ℕ) : ℤ → Search.Boxes
  | .ofNat a => fun t => (lo b t ^ a, hi b t ^ a)
  | .negSucc a => fun t => ((hi b t ^ (a+1))⁻¹, (lo b t ^ (a+1))⁻¹)

theorem scalar_ready (a : ℤ) (b : ℕ) (hb : 0 < b) :
    Search.Contains (scalarBoxes b a) (Real.exp ((a:ℝ) / b)) ∧
    Search.Stops (scalarBoxes b a) := by
  obtain ⟨hl,hu⟩ := limits hb
  by_cases ha : a = 0
  · subst a
    constructor
    · intro t
      simp [scalarBoxes]
    · intro n
      refine ⟨0, ?_⟩
      simp [scalarBoxes]
  have hx := exp_irrational a b ha hb
  cases a with
  | ofNat a =>
    have he : Real.exp ((↑(Int.ofNat a) : ℝ) / b) = Real.exp (1/(b:ℝ)) ^ a := by
      rw [← Real.exp_nat_mul]
      simp [div_eq_mul_inv]
    constructor
    · intro t
      obtain ⟨hp,hq,hr,_⟩ := endpoints hb t
      rw [he]
      simp only [scalarBoxes, Rat.cast_pow]
      exact ⟨pow_le_pow_left₀ hp.le hq a, pow_le_pow_left₀ (Real.exp_pos _).le hr a⟩
    · apply Search.stops_irrational hx
      · simpa only [he, scalarBoxes, Rat.cast_pow] using hl.pow a
      · simpa only [he, scalarBoxes, Rat.cast_pow] using hu.pow a
  | negSucc a =>
    have he : Real.exp ((↑(Int.negSucc a) : ℝ) / b) =
        (Real.exp (1/(b:ℝ)) ^ (a+1))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      simp [Int.cast_negSucc, div_eq_mul_inv]
      ring
    have hn : Real.exp (1/(b:ℝ)) ^ (a+1) ≠ 0 := by positivity
    constructor
    · intro t
      obtain ⟨hp,hq,hr,_⟩ := endpoints hb t
      rw [he]
      simp only [scalarBoxes, Rat.cast_inv, Rat.cast_pow]
      exact ⟨inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hr _),
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le hq _)⟩
    · apply Search.stops_irrational hx
      · simpa only [he, scalarBoxes, Rat.cast_inv, Rat.cast_pow] using (hu.pow (a+1)).inv₀ hn
      · simpa only [he, scalarBoxes, Rat.cast_inv, Rat.cast_pow] using (hl.pow (a+1)).inv₀ hn

def scalarPrefix (a : ℤ) (b : ℕ) (hb : 0 < b) : ℕ → ℤ :=
  Search.read (scalarBoxes b a) (scalar_ready a b hb).2

theorem canonical (a : ℤ) (b : ℕ) (hb : 0 < b) :
    Binary.Correct (Real.exp ((a:ℝ)/b)) (scalarPrefix a b hb) :=
  Binary.BX01 (Search.read_spec (scalar_ready a b hb).1 (scalar_ready a b hb).2)

end ArithmeticExpNormal.Scalar
