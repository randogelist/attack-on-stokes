import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite Gram minimization for the principal bridge

The Gram entries in §35 are real. The hypothesis on the distinguished
coordinate is the finite form of the constant coefficient bound
`|Q(0)|² ≤ ‖Q F_X‖²` when `F_X(0) = 1`. The regularization parameter is
arbitrary and positive. In particular it may be specialized to `3 / N`.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def gramAction (G : Matrix ι ι ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := ∑ j, G i j * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    change (∑ j, G i j * (c * x j)) = c * ∑ j, G i j * x j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

def gramForm (G : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * (∑ j, G i j * y j)

def gramShift (G : Matrix ι ι ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  G + r • (1 : Matrix ι ι ℝ)

def gramCost (G : Matrix ι ι ℝ) (r : ℝ) (o : ι) (x : ι → ℝ) : ℝ :=
  1 - 2 * x o + gramForm G x x + r * ∑ i, (x i)^2

def gramOptimizer (G : Matrix ι ι ℝ) (r : ℝ) (o : ι) (i : ι) : ℝ :=
  (gramShift G r)⁻¹ i o

private theorem gramShift_entry (G : Matrix ι ι ℝ) (r : ℝ) (i j : ι) :
    gramShift G r i j = G i j + if i = j then r else 0 := by
  by_cases h : i = j <;> simp [gramShift, Matrix.one_apply, h]

theorem gramForm_shift (G : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) :
    gramForm (gramShift G r) x x = gramForm G x x + r * ∑ i, (x i)^2 := by
  unfold gramForm
  simp only [gramShift_entry, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem gramForm_flip (B : Matrix ι ι ℝ)
    (hs : ∀ i j, B i j = B j i) (x y : ι → ℝ) :
    gramForm B x y = gramForm B y x := by
  simp only [gramForm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

private theorem gramForm_sub (B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    gramForm B (x - y) (x - y) =
      gramForm B x x - gramForm B x y - gramForm B y x + gramForm B y y := by
  change (∑ i, (x - y) i * gramAction B (x - y) i) = _
  rw [map_sub]
  unfold gramForm
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x i - y i) * ((∑ j, B i j * x j) - ∑ j, B i j * y j) = _
  ring

private theorem gram_sq_le (x : ι → ℝ) (i : ι) : (x i)^2 ≤ ∑ j, (x j)^2 :=
  Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

variable {G : Matrix ι ι ℝ} {r : ℝ} {o : ι}

private theorem gramShift_lower
    (hG : ∀ x : ι → ℝ, (x o)^2 ≤ gramForm G x x)
    (hr : 0 < r) (x : ι → ℝ) (i : ι) :
    r * (x i)^2 ≤ gramForm (gramShift G r) x x := by
  rw [gramForm_shift]
  exact (mul_le_mul_of_nonneg_left (gram_sq_le x i) hr.le).trans
    (le_add_of_nonneg_left ((sq_nonneg _).trans (hG x)))

private theorem gramShift_zero
    (hG : ∀ x : ι → ℝ, (x o)^2 ≤ gramForm G x x)
    (hr : 0 < r) (x : ι → ℝ) (hx : gramForm (gramShift G r) x x = 0) :
    x = 0 := by
  funext i
  change x i = 0
  by_contra h
  have hl := gramShift_lower hG hr x i
  rw [hx] at hl
  exact (not_lt_of_ge hl) (mul_pos hr (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h).symm))

/-- Invertibility is a consequence of the coefficient bound and positive penalty. -/
theorem gram_shift_mul_inv
    (hG : ∀ x : ι → ℝ, (x o)^2 ≤ gramForm G x x) (hr : 0 < r) :
    gramShift G r * (gramShift G r)⁻¹ = 1 := by
  let B := gramShift G r
  have hinj : Function.Injective (gramAction B) := by
    intro x y h
    have hz : gramAction B (x - y) = 0 := by rw [map_sub, h, sub_self]
    apply sub_eq_zero.mp
    apply gramShift_zero hG hr
    change (∑ i, (x - y) i * gramAction B (x - y) i) = 0
    simp [hz]
  have hsurj : Function.Surjective (gramAction B) :=
    LinearMap.injective_iff_surjective.mp hinj
  let col (j : ι) : ι → ℝ := Classical.choose
    (hsurj (fun i => (1 : Matrix ι ι ℝ) i j))
  let D : Matrix ι ι ℝ := Matrix.of (fun i j => col j i)
  have hBD : B * D = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    exact congrFun (Classical.choose_spec (hsurj (fun k => (1 : Matrix ι ι ℝ) k j))) i
  have hd : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have he := congrArg (fun M : Matrix ι ι ℝ => M.det) hBD
    change (B * D).det = (1 : Matrix ι ι ℝ).det at he
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at he
    exact zero_ne_one he
  exact Matrix.mul_nonsing_inv B hd

private theorem gram_normal_pair
    (hG : ∀ x : ι → ℝ, (x o)^2 ≤ gramForm G x x) (hr : 0 < r)
    (x : ι → ℝ) :
    gramForm (gramShift G r) x (gramOptimizer G r o) = x o := by
  have he (i : ι) :
      (∑ j, gramShift G r i j * gramOptimizer G r o j) =
        (1 : Matrix ι ι ℝ) i o := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i o) (gram_shift_mul_inv hG hr)
    change (gramShift G r * (gramShift G r)⁻¹) i o = (1 : Matrix ι ι ℝ) i o at h
    rw [Matrix.mul_apply] at h
    exact h
  simp only [gramForm, he, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The exact remainder at an arbitrary real trial vector. -/
theorem gram_cost_gap (hs : ∀ i j, G i j = G j i)
    (hG : ∀ x : ι → ℝ, (x o)^2 ≤ gramForm G x x) (hr : 0 < r)
    (x : ι → ℝ) :
    gramCost G r o x = 1 - (gramShift G r)⁻¹ o o +
      gramForm (gramShift G r) (x - gramOptimizer G r o) (x - gramOptimizer G r o) := by
  have hs' : ∀ i j, gramShift G r i j = gramShift G r j i := by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · rw [gramShift_entry, gramShift_entry, hs i j, if_neg h, if_neg (Ne.symm h)]
  rw [gramForm_sub, gramForm_flip _ hs' (gramOptimizer G r o) x,
    gram_normal_pair hG hr x, gram_normal_pair hG hr (gramOptimizer G r o),
    gramForm_shift, gramCost, gramOptimizer]
  ring

/-- The inverse column is the unique minimizer, with a strictly positive
explicit lower bound for the minimum. -/
theorem gram_optimizer (hs : ∀ i j, G i j = G j i)
    (hG : ∀ x : ι → ℝ, (x o)^2 ≤ gramForm G x x) (hr : 0 < r) :
    gramCost G r o (gramOptimizer G r o) = 1 - (gramShift G r)⁻¹ o o ∧
    (∀ x, 1 - (gramShift G r)⁻¹ o o ≤ gramCost G r o x) ∧
    (∀ x, gramCost G r o x = 1 - (gramShift G r)⁻¹ o o → x = gramOptimizer G r o) ∧
    r / (1 + r) ≤ 1 - (gramShift G r)⁻¹ o o ∧ 1 - (gramShift G r)⁻¹ o o ≤ 1 := by
  have hopt : gramCost G r o (gramOptimizer G r o) = 1 - (gramShift G r)⁻¹ o o := by
    rw [gram_cost_gap hs hG hr, sub_self]
    simp [gramForm]
  have hmin (x : ι → ℝ) : 1 - (gramShift G r)⁻¹ o o ≤ gramCost G r o x := by
    rw [gram_cost_gap hs hG hr]
    exact le_add_of_nonneg_right ((mul_nonneg hr.le (sq_nonneg _)).trans
      (gramShift_lower hG hr (x - gramOptimizer G r o) o))
  refine ⟨hopt, hmin, ?_, ?_, ?_⟩
  · intro x he
    rw [gram_cost_gap hs hG hr] at he
    exact sub_eq_zero.mp (gramShift_zero hG hr (x - gramOptimizer G r o)
      (by linarith only [he]))
  · rw [← hopt]
    let x := gramOptimizer G r o
    have hp : 0 < 1 + r := add_pos zero_lt_one hr
    apply (div_le_iff₀ hp).mpr
    have hq : 1 - 2 * x o + (x o)^2 + r * (x o)^2 ≤ gramCost G r o x :=
      add_le_add (add_le_add le_rfl (hG x)) (mul_le_mul_of_nonneg_left (gram_sq_le x o) hr.le)
    calc
      r ≤ (1 - 2 * x o + (x o)^2 + r * (x o)^2) * (1 + r) := by
        nlinarith only [sq_nonneg ((1 + r) * x o - 1)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq hp.le
  · simpa [gramCost, gramForm] using hmin 0

/-- The real part of the Hermitian quadratic cost for complex trial vectors. -/
def gramComplexCost (G : Matrix ι ι ℝ) (r : ℝ) (o : ι) (z : ι → ℂ) : ℝ :=
  1 - 2 * (z o).re +
    ∑ i, ∑ j, (star (z i) * (gramShift G r i j : ℂ) * z j).re

theorem gram_complex_split (G : Matrix ι ι ℝ) (r : ℝ) (o : ι) (z : ι → ℂ) :
    gramComplexCost G r o z =
      gramCost G r o (fun i => (z i).re) +
      gramForm (gramShift G r) (fun i => (z i).im) (fun i => (z i).im) := by
  have he : (∑ i, ∑ j, (star (z i) * (gramShift G r i j : ℂ) * z j).re) =
      gramForm (gramShift G r) (fun i => (z i).re) (fun i => (z i).re) +
      gramForm (gramShift G r) (fun i => (z i).im) (fun i => (z i).im) := by
    simp only [gramForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [gramComplexCost, he, gramForm_shift G r (fun i => (z i).re), gramCost]
  ring

/-- Allowing imaginary coordinates leaves the attained minimum unchanged. -/
theorem gram_complex_optimizer (hs : ∀ i j, G i j = G j i)
    (hG : ∀ x : ι → ℝ, (x o)^2 ≤ gramForm G x x) (hr : 0 < r) :
    gramComplexCost G r o (fun i => (gramOptimizer G r o i : ℂ)) =
      1 - (gramShift G r)⁻¹ o o ∧
    ∀ z, 1 - (gramShift G r)⁻¹ o o ≤ gramComplexCost G r o z := by
  have hm := gram_optimizer hs hG hr
  constructor
  · rw [gram_complex_split]
    simpa [gramForm] using hm.1
  · intro z
    rw [gram_complex_split]
    exact (hm.2.1 (fun i => (z i).re)).trans (le_add_of_nonneg_right
      ((mul_nonneg hr.le (sq_nonneg _)).trans (gramShift_lower hG hr (fun i => (z i).im) o)))

/-- A comparison error dominated by the penalty transfers every lower
bound for the limiting residual to the finite inverse entry. -/
theorem gram_comparison (hs : ∀ i j, G i j = G j i)
    (hG : ∀ x : ι → ℝ, (x o)^2 ≤ gramForm G x x) (hr : 0 < r)
    (H : Matrix ι ι ℝ) (d : ℝ)
    (hd : ∀ x : ι → ℝ, d ≤ 1 - 2 * x o + gramForm H x x)
    (he : ∀ x : ι → ℝ, gramForm H x x - gramForm G x x ≤ r * ∑ i, (x i)^2) :
    d ≤ 1 - (gramShift G r)⁻¹ o o := by
  rw [← (gram_optimizer hs hG hr).1, gramCost]
  linarith only [hd (gramOptimizer G r o), he (gramOptimizer G r o)]

end PrimeRadialHeatIsometry.PrincipalBridge

end
