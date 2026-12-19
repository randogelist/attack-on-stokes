import PreLean.Spine.Admission.PAHVRBRAsymptotics

/-!
# Finite shifts of the binomial response

Each shift removes one geometric sequence from a prefix. The factors
start at index 1 since the von Mangoldt weight at integer 1 is zero.
-/

noncomputable section

namespace Secondgen.Admission

def brBase (m : ℕ) : ℂ := ((1 + point m : ℝ) : ℂ)

def brShift : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, u, N => u N
  | d + 1, u, N => brShift d u (N + 1) - brBase (d + 1) * brShift d u N

def brFactor (d m : ℕ) : ℂ :=
  ∏ i ∈ Finset.range d, (brBase m - brBase (i + 1))

theorem brBase_ne (m : ℕ) : brBase m ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg zero_lt_one (point_mem m).1).ne'

theorem brBase_injective : Function.Injective brBase := by
  intro m n h
  unfold brBase at h
  exact point_strictAnti.injective (add_left_cancel (Complex.ofReal_injective h))

theorem brFactor_succ (d m : ℕ) :
    brFactor (d + 1) m = brFactor d m * (brBase m - brBase (d + 1)) := by
  unfold brFactor
  rw [Finset.prod_range_succ]

theorem brFactor_ne {d m : ℕ} (hm : d < m) : brFactor d m ≠ 0 := by
  unfold brFactor
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact sub_ne_zero.mpr fun he => (show m ≠ i + 1 by omega) (brBase_injective he)

theorem brFactor_zero {d m : ℕ} (h : 0 < m) (hm : m ≤ d) : brFactor d m = 0 := by
  unfold brFactor
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m - 1 < d)) ?_
  rw [show m - 1 + 1 = m by omega, sub_self]

theorem brShift_sub (d : ℕ) (u v : ℕ → ℂ) (N : ℕ) :
    brShift d (fun i => u i - v i) N = brShift d u N - brShift d v N := by
  induction d generalizing N with
  | zero => rfl
  | succ d ih =>
    simp only [brShift, ih]
    ring

/-- A shift of order d reads only the d + 1 consecutive values starting at N. -/
theorem brShift_congr (d : ℕ) {u v : ℕ → ℂ} (N : ℕ)
    (h : ∀ i, N ≤ i → i ≤ N + d → u i = v i) : brShift d u N = brShift d v N := by
  induction d generalizing N with
  | zero => exact h N le_rfl (by omega)
  | succ d ih =>
    have h₀ := ih N (fun i hi hj => h i hi (by omega))
    have h₁ := ih (N + 1) (fun i hi hj => h i (by omega) (by omega))
    simp only [brShift, h₀, h₁]

/-- Each geometric term is multiplied by the product of its base differences. -/
theorem brShift_prefix (p : Poly) (d M N : ℕ) (c : ℂ) :
    brShift d (fun i => c * brPrefix p M i) N =
      ∑ n ∈ Finset.range M, c * mangoldtBeta p.vars p n * brFactor d n * brBase n ^ N := by
  induction d generalizing N with
  | zero =>
    simp only [brShift, brPrefix, brFactor, Finset.range_zero, Finset.prod_empty,
      mul_one, brBase, Finset.mul_sum, mul_assoc]
  | succ d ih =>
    simp only [brShift, ih, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [brFactor_succ, pow_succ]
    ring

end Secondgen.Admission
