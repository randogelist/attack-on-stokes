import OZDI_asym.NumericalDensity.Perm
import Mathlib.Algebra.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral coefficient bounds for a finite multiplication matrix

For a transcendence basis T the intended ring is ℤ[T]. On the larger
ring of polynomials in T with algebraic coefficients, the sum of absolute
coefficients is submultiplicative and has a unit gap on nonzero members
of ℤ[T]. A bound is a relation, so no norm on the whole of ℂ is needed.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.NumericalDensity

/-- Only the explicitly listed coefficient laws are used. -/
structure CoeffModel where
  integral : Subring ℂ
  bound : ℂ → ℝ → Prop
  zero : bound 0 0
  one : bound 1 1
  mono : ∀ {z a b}, bound z a → a ≤ b → bound z b
  sub : ∀ {x y a b}, bound x a → bound y b → bound (x - y) (a + b)
  add : ∀ {x y a b}, bound x a → bound y b → bound (x + y) (a + b)
  neg : ∀ {x a}, bound x a → bound (-x) a
  mul : ∀ {x y a b}, bound x a → bound y b → bound (x * y) (a * b)
  alg : ∀ {x}, IsAlgebraic ℚ x → bound x ‖x‖
  gap : ∀ {x a}, x ∈ integral → x ≠ 0 → bound x a → 1 ≤ a

namespace CoeffModel

variable (M : CoeffModel)

private theorem sum_bound {ι : Type} (s : Finset ι) (f : ι → ℂ) (c : ℝ)
    (h : ∀ i, M.bound (f i) c) :
    M.bound (∑ i ∈ s, f i) ((s.card : ℝ) * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((s.card : ℝ) * c)]
    exact M.add (h a) ih

/-- A product and its perturbation share one geometric majorant. -/
private theorem product_bound {ι : Type} (s : Finset ι) (f g : ι → ℂ) (H t : ℝ) (ht0 : 0 ≤ t)
    (hf : ∀ i, M.bound (f i) H)
    (hg : ∀ i, M.bound (g i) (2 * H))
    (hd : ∀ i, M.bound (g i - f i) (t * H)) :
    M.bound (∏ i ∈ s, g i) ((2 * H) ^ s.card) ∧
    M.bound ((∏ i ∈ s, g i) - ∏ i ∈ s, f i) (t * (2 * H) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self, Finset.card_empty, pow_zero, mul_one]
    exact ⟨M.one, M.mono M.zero ht0⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      pow_succ']
    refine ⟨M.mul (hg a) ih.1, ?_⟩
    rw [show g a * (∏ i ∈ s, g i) - f a * (∏ i ∈ s, f i) =
      (g a - f a) * (∏ i ∈ s, g i) + f a * ((∏ i ∈ s, g i) - ∏ i ∈ s, f i) by ring]
    have hb := M.add (M.mul (hd a) ih.1) (M.mul (hf a) ih.2)
    exact M.mono hb (by
      apply le_of_eq
      ring)

/-- If two matrices have entries differing by at most tH in this model,
the difference of the determinants costs at most t(2dH)^d. -/
theorem det_difference {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {H t : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t)
    (ha : ∀ i j, M.bound (A i j) H)
    (hb : ∀ i j, M.bound (B i j) (2 * H))
    (hd : ∀ i j, M.bound (B i j - A i j) (t * H)) :
    M.bound (B.det - A.det) (t * ((d : ℝ) * (2 * H)) ^ d) := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine M.mono (M.sum_bound (Finset.univ : Finset (Equiv.Perm (Fin d)))
    _ (t * (2 * H) ^ d) ?_) ?_
  · intro σ
    have h := (M.product_bound (Finset.univ : Finset (Fin d))
      (fun i => A (σ i) i) (fun i => B (σ i) i)
      H t ht (fun i => ha (σ i) i) (fun i => hb (σ i) i) (fun i => hd (σ i) i)).2
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [← smul_sub]
    rcases perm_sign_cases σ with hp | hp
    · simpa only [hp, one_smul] using h
    · simpa only [hp, Units.neg_smul, one_smul] using M.neg h
  · have hc : ((Finset.univ : Finset (Equiv.Perm (Fin d))).card : ℝ) ≤ (d : ℝ) ^ d := by
      exact_mod_cast perm_count d
    calc
      _ ≤ (d : ℝ) ^ d * (t * (2 * H) ^ d) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by
        rw [mul_pow (d : ℝ)]
        ring

end CoeffModel

/-- Clearing the denominator of multiplication by the centered value x gives A.
The equation at x is a singular pencil, whereas the constant matrix is invertible. -/
structure Coordinate (M : CoeffModel) (D : ℕ) (H : ℝ) (x : ℂ) where
  A : Matrix (Fin D) (Fin D) ℂ
  q : ℂ
  q_ne : q ≠ 0
  q_int : q ∈ M.integral
  q_bound : M.bound q H
  entry_int : ∀ i j, A i j ∈ M.integral
  entry_bound : ∀ i j, M.bound (A i j) H
  regular : A.det ≠ 0
  singular : (A - Matrix.diagonal (fun _ : Fin D => x * q)).det = 0

/-- A nonzero algebraic centered value pays the inverse determinant cost. -/
theorem Coordinate.separation {M : CoeffModel} {D : ℕ} {H : ℝ} {x : ℂ}
    (c : Coordinate M D H x) (hH : 0 ≤ H) (hx : ‖x‖ ≤ 1) (ha : IsAlgebraic ℚ x) :
    1 ≤ ‖x‖ * ((D : ℝ) * (2 * H)) ^ D := by
  classical
  let B := c.A - Matrix.diagonal (fun _ : Fin D => x * c.q)
  have diff (i j : Fin D) : M.bound (B i j - c.A i j) (‖x‖ * H) := by
    have he : B i j - c.A i j = -(Matrix.diagonal (fun _ : Fin D => x * c.q) i j) := by
      simp only [B, Matrix.sub_apply]
      ring
    rw [he]
    apply M.neg
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact M.mul (M.alg ha) c.q_bound
    · rw [Matrix.diagonal_apply_ne _ h]
      exact M.mono M.zero (by positivity)
  have hb (i j : Fin D) : M.bound (B i j) (2 * H) := by
    have h := M.add (diff i j) (c.entry_bound i j)
    rw [sub_add_cancel] at h
    exact M.mono h (by linarith only [mul_le_mul_of_nonneg_right hx hH])
  have ht := M.det_difference c.A B hH (norm_nonneg x) c.entry_bound hb diff
  have hB : B.det = 0 := c.singular
  rw [hB, zero_sub] at ht
  have hi := det_integral M.integral c.A c.entry_int
  exact M.gap (M.integral.neg_mem hi) (neg_ne_zero.mpr c.regular) ht

end Secondgen.Admission.OZDIAsym.NumericalDensity

end
