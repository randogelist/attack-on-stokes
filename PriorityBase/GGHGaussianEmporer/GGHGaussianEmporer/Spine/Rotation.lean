import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! BX15–BX17. The deterministic cube, integer variation and the
integrated rotation estimate. Stationarity is an input about the law. -/
noncomputable section

open MeasureTheory

namespace GGHGaussianEmporer.Rotation

def rect (u : Bool → Bool → ℤ) : ℤ :=
  u false false - u true false - u false true + u true true

theorem rect_bounds (u : Bool → Bool → ℤ)
    (hu : ∀ a b, u a b = 0 ∨ u a b = 1) : -2 ≤ rect u ∧ rect u ≤ 2 := by
  have h₀ := hu false false
  have h₁ := hu true false
  have h₂ := hu false true
  have h₃ := hu true true
  unfold rect
  omega

def mixed (f : Bool → Bool → Bool → ℝ) : ℝ :=
  (f false false false - f true false false - f false true false + f true true false) -
  (f false false true - f true false true - f false true true + f true true true)

theorem remove_pairs (f : Bool → Bool → Bool → ℝ)
    (ab ac bc : Bool → Bool → ℝ) :
    mixed (fun a b c => f a b c + ab a b + ac a c + bc b c) = mixed f := by
  unfold mixed
  ring

theorem mixed_cast (u : Bool → Bool → Bool → ℤ) :
    mixed (fun a b c => (u a b c : ℝ)) =
      (rect (fun a b => u a b false) : ℝ) - (rect (fun a b => u a b true) : ℝ) := by
  simp only [mixed, rect, Int.cast_add, Int.cast_sub]

/-- The gap between distinct integers turns total variation into squared variation. -/
theorem step (a b : ℤ) : |(a : ℝ) - (b : ℝ)| ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  by_cases hab : a = b
  · simp [hab]
  have h₀ : (0 : ℤ) < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have h₁ : (1 : ℤ) ≤ |a - b| := by omega
  have h₂ : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    have hm : ((1 : ℤ) : ℝ) ≤ ((|a - b| : ℤ) : ℝ) := Int.cast_le.mpr h₁
    simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using hm
  calc
    _ = |(a : ℝ) - (b : ℝ)| * 1 := (mul_one _).symm
    _ ≤ |(a : ℝ) - (b : ℝ)| * |(a : ℝ) - (b : ℝ)| :=
      mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
    _ = _ := by rw [← pow_two, sq_abs]

theorem variation (p : ℕ → ℤ) (k : ℕ) :
    |(p k : ℝ) - (p 0 : ℝ)| ≤
      ∑ i ∈ Finset.range k, ((p (i+1) : ℝ) - (p i : ℝ)) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc
      _ = |((p k : ℝ) - (p 0 : ℝ)) + ((p (k+1) : ℝ) - (p k : ℝ))| := by
        apply congrArg (fun r : ℝ => |r|)
        ring
      _ ≤ |(p k : ℝ) - (p 0 : ℝ)| + |(p (k+1) : ℝ) - (p k : ℝ)| :=
        abs_add_le _ _
      _ ≤ _ := add_le_add ih (step _ _)

theorem telescope (p : ℕ → ℤ) (k : ℕ) (hp : ∀ i, -2 ≤ p i ∧ p i ≤ 2) :
    ((p k : ℝ) - (p 0 : ℝ)) ^ 2 ≤
      4 * ∑ i ∈ Finset.range k, ((p (i+1) : ℝ) - (p i : ℝ)) ^ 2 := by
  have b : |(p k : ℝ) - (p 0 : ℝ)| ≤ 4 := by
    have h : |p k - p 0| ≤ (4 : ℤ) := by
      have hk := hp k
      have hz := hp 0
      apply abs_le.mpr
      omega
    have hm : ((|p k - p 0| : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) := Int.cast_le.mpr h
    simp only [Int.cast_abs, Int.cast_sub, Int.cast_four] at hm
    exact hm
  calc
    _ = |(p k : ℝ) - (p 0 : ℝ)| * |(p k : ℝ) - (p 0 : ℝ)| := by
      rw [← pow_two, sq_abs]
    _ ≤ 4 * |(p k : ℝ) - (p 0 : ℝ)| :=
      mul_le_mul_of_nonneg_right b (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (variation p k) (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]

def cost (p : ℕ → Ω → ℤ) (i j : ℕ) (x : Ω) : ℝ :=
  ((p i x : ℝ) - (p j x : ℝ)) ^ 2

/-- At fixed k the endpoint uses a fresh third draw and each step has the
same second moment. These equalities are the Gaussian input, not a decay bound. -/
structure Law (μ : Measure Ω) (full : ℝ) (V : ℕ → ℝ) where
  corners : ℕ → ℕ → Ω → Bool → Bool → ℤ
  binary : ∀ k i x a b, corners k i x a b = 0 ∨ corners k i x a b = 1
  end_int : ∀ k, 0 < k → Integrable (cost (fun i x => rect (corners k i x)) k 0) μ
  step_int : ∀ k, 0 < k → ∀ i < k,
    Integrable (cost (fun j x => rect (corners k j x)) (i+1) i) μ
  end_eq : ∀ k, 0 < k →
    (∫ x, cost (fun i y => rect (corners k i y)) k 0 x ∂μ) = 8 * full
  step_eq : ∀ k, 0 < k → ∀ i < k,
    (∫ x, cost (fun j y => rect (corners k j y)) (i+1) i x ∂μ) = V k

theorem bound {μ : Measure Ω} {full : ℝ} {V : ℕ → ℝ}
    (h : Law μ full V) (k : ℕ) (hk : 0 < k) :
    2 * full ≤ (k : ℝ) * V k := by
  let p : ℕ → Ω → ℤ := fun i x => rect (h.corners k i x)
  let f : ℕ → Ω → ℝ := fun i => cost p (i+1) i
  have hi : ∀ i ∈ Finset.range k, Integrable (f i) μ := fun i hi =>
    h.step_int k hk i (Finset.mem_range.mp hi)
  have hf : ∀ i ∈ Finset.range k, (∫ x, f i x ∂μ) = V k := fun i hi =>
    h.step_eq k hk i (Finset.mem_range.mp hi)
  have hsum : (∫ x, ∑ i ∈ Finset.range k, f i x ∂μ) = (k : ℝ) * V k := by
    rw [integral_finsetSum (Finset.range k) hi]
    calc
      _ = ∑ _i ∈ Finset.range k, V k := Finset.sum_congr rfl hf
      _ = _ := by simp [nsmul_eq_mul]
  have ht : cost p k 0 ≤ fun x => (4 : ℝ) * ∑ i ∈ Finset.range k, f i x := by
    intro x
    exact telescope (fun i => p i x) k (fun i => rect_bounds _ (h.binary k i x))
  have hend : Integrable (cost p k 0) μ := h.end_int k hk
  have hval : (∫ x, cost p k 0 x ∂μ) = 8 * full := h.end_eq k hk
  have hm := integral_mono hend ((integrable_finsetSum (Finset.range k) hi).const_mul 4) ht
  rw [hval, integral_const_mul, hsum] at hm
  linarith

end GGHGaussianEmporer.Rotation
