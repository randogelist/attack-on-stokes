import OZDI_asym.DensityOne.Monomials
import OZDI_asym.DensityOne.ExponentialZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A weighted Rolle step on the finite exponential grid

Multiplying both sides by the same positive exponential preserves agreement
at every sample. Differentiating gives a triangular operation on the grid
coefficients and an explicit differential operator on the polynomial.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def expGrid (t : ℕ) (a : Index → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), ∑ m ∈ Finset.range (t + 1),
    a (k, m) * x ^ m * Real.exp (-(2 * (k : ℝ)) * x)

def expStep (l : ℕ) (a : Index → ℝ) (i : Index) : ℝ :=
  (2 * (l : ℝ) - 2 * (i.1 : ℝ)) * a i + ((i.2 : ℝ) + 1) * a (i.1, i.2 + 1)

def polyStep (l : ℕ) (g : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative g + Polynomial.C (2 * (l : ℝ)) * g

private theorem row_hasDerivAt (t : ℕ) (v : ℕ → ℝ) (hv : v (t + 1) = 0) (x : ℝ) :
    HasDerivAt (fun y => ∑ m ∈ Finset.range (t + 1), v m * y ^ m)
      (∑ m ∈ Finset.range (t + 1), ((m : ℝ) + 1) * v (m + 1) * x ^ m) x := by
  have h : HasDerivAt (fun y => ∑ m ∈ Finset.range (t + 1), v m * y ^ m)
      (∑ m ∈ Finset.range (t + 1), v m * ((m : ℝ) * x ^ (m - 1))) x := by
    refine HasDerivAt.fun_sum (A := fun m y => v m * y ^ m)
      (A' := fun m => v m * ((m : ℝ) * x ^ (m - 1))) ?_
    exact fun m _ => (hasDerivAt_pow m x).const_mul (v m)
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ' _ t, Finset.sum_range_succ _ t]
  simp only [hv, Nat.cast_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    zero_mul, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem weighted_row_hasDerivAt (t : ℕ) (v : ℕ → ℝ) (hv : v (t + 1) = 0)
    (r x : ℝ) :
    HasDerivAt
      (fun y => (∑ m ∈ Finset.range (t + 1), v m * y ^ m) * Real.exp (r * y))
      ((∑ m ∈ Finset.range (t + 1),
        (r * v m + ((m : ℝ) + 1) * v (m + 1)) * x ^ m) * Real.exp (r * x)) x := by
  refine ((row_hasDerivAt t v hv x).mul ((hasDerivAt_id' x).const_mul r).exp).congr_deriv ?_
  simp only [Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem weighted_expGrid_eq (t l : ℕ) (a : Index → ℝ) (x : ℝ) :
    Real.exp (2 * (l : ℝ) * x) * expGrid t a x =
      ∑ k ∈ Finset.range (t + 1),
        (∑ m ∈ Finset.range (t + 1), a (k, m) * x ^ m) *
          Real.exp ((2 * (l : ℝ) - 2 * (k : ℝ)) * x) := by
  simp only [expGrid, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [sub_mul, sub_eq_add_neg, Real.exp_add, neg_mul]
  ring

theorem weighted_expGrid_hasDerivAt (t l : ℕ) (a : Index → ℝ)
    (ha : ∀ k ≤ t, a (k, t + 1) = 0) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (2 * (l : ℝ) * y) * expGrid t a y)
      (Real.exp (2 * (l : ℝ) * x) * expGrid t (expStep l a) x) x := by
  simp only [weighted_expGrid_eq]
  refine HasDerivAt.fun_sum
    (A := fun k y => (∑ m ∈ Finset.range (t + 1), a (k, m) * y ^ m) *
      Real.exp ((2 * (l : ℝ) - 2 * (k : ℝ)) * y))
    (A' := fun k => (∑ m ∈ Finset.range (t + 1), expStep l a (k, m) * x ^ m) *
      Real.exp ((2 * (l : ℝ) - 2 * (k : ℝ)) * x)) ?_
  intro k hk
  exact weighted_row_hasDerivAt t (fun m => a (k, m))
    (ha k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (2 * (l : ℝ) - 2 * (k : ℝ)) x

private theorem weighted_poly_hasDerivAt (l : ℕ) (g : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (2 * (l : ℝ) * y) * g.eval y)
      (Real.exp (2 * (l : ℝ) * x) * (polyStep l g).eval x) x := by
  refine ((((hasDerivAt_id' x).const_mul (2 * (l : ℝ))).exp).mul
    (g.hasDerivAt x)).congr_deriv ?_
  rw [polyStep, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- Keep a pair of enclosing original samples for each derivative zero. -/
private theorem rolle_bracketed (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (Z : Finset ℝ) :
    (∀ x ∈ Z, f x = 0) →
    ∃ T : Finset ℝ, Z.card ≤ T.card + 1 ∧ (∀ x ∈ T, g x = 0) ∧
      ∀ x ∈ T, ∃ z ∈ Z, ∃ w ∈ Z, z < x ∧ x < w := by
  classical
  induction Z using Finset.induction_on_min with
  | empty => exact fun _ => ⟨∅, by simp⟩
  | insert a S ha ih =>
    intro hz
    have hS : ∀ x ∈ S, f x = 0 := fun x hx => hz x (Finset.mem_insert_of_mem hx)
    by_cases hne : S.Nonempty
    · obtain ⟨T, hc, hT, hinter⟩ := ih hS
      have hmin := S.min'_mem hne
      have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
      obtain ⟨y, hy, hgy⟩ := exists_hasDerivAt_eq_zero (f' := g)
        (ha _ hmin) hf.continuousOn
        ((hz a (Finset.mem_insert_self _ _)).trans (hS _ hmin).symm)
        (fun x _ => hd x)
      have hyT : y ∉ T := by
        intro h
        obtain ⟨z, hzS, _, _, hzy, _⟩ := hinter y h
        exact (not_lt_of_ge (S.min'_le z hzS)) (hzy.trans hy.2)
      have haS : a ∉ S := fun h => (lt_irrefl a) (ha _ h)
      refine ⟨insert y T, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem hyT]
        exact Nat.succ_le_succ hc
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hgy
        · exact hT x hxT
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact ⟨a, Finset.mem_insert_self _ _, _, Finset.mem_insert_of_mem hmin, hy.1, hy.2⟩
        · obtain ⟨z, hzS, w, hwS, hzx, hxw⟩ := hinter x hxT
          exact ⟨z, Finset.mem_insert_of_mem hzS, w, Finset.mem_insert_of_mem hwS, hzx, hxw⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp⟩

/-- A weighted differentiation loses at most one sample and preserves the
original closed interval. -/
theorem weighted_rolle (t l : ℕ) (a : Index → ℝ) (ha : ∀ k ≤ t, a (k, t + 1) = 0)
    (g : Polynomial ℝ) (Z : Finset ℝ) {s : ℕ}
    (hZ : ∀ x ∈ Z, 0 ≤ x ∧ x ≤ (s : ℝ))
    (he : ∀ x ∈ Z, expGrid t a x = g.eval x) :
    ∃ T : Finset ℝ, Z.card ≤ T.card + 1 ∧
      (∀ x ∈ T, 0 ≤ x ∧ x ≤ (s : ℝ)) ∧
      ∀ x ∈ T, expGrid t (expStep l a) x = (polyStep l g).eval x := by
  let w (x : ℝ) := Real.exp (2 * (l : ℝ) * x)
  let F (x : ℝ) := w x * expGrid t a x - w x * g.eval x
  let G (x : ℝ) := w x * expGrid t (expStep l a) x - w x * (polyStep l g).eval x
  have hd : ∀ x, HasDerivAt F (G x) x := fun x =>
    (weighted_expGrid_hasDerivAt t l a ha x).sub (weighted_poly_hasDerivAt l g x)
  have hz : ∀ x ∈ Z, F x = 0 := by
    intro x hx
    unfold F
    rw [he x hx, sub_self]
  obtain ⟨T, hc, hT, hinter⟩ := rolle_bracketed F G hd Z hz
  refine ⟨T, hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hzZ, y, hyZ, hzx, hxy⟩ := hinter x hx
    exact ⟨(hZ z hzZ).1.trans hzx.le, hxy.le.trans (hZ y hyZ).2⟩
  · intro x hx
    have hne : w x ≠ 0 := (Real.exp_pos _).ne'
    exact mul_left_cancel₀ hne (sub_eq_zero.mp (hT x hx))

end Secondgen.Admission.OZDIAsym.DensityOne

end
