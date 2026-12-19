import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each root between zero and one controls the height of the quotient by its linear factor. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

open Polynomial

private theorem quotient_bound (P Q : Polynomial ℝ) (H y : ℝ)
    (hy : 0 < y) (hy' : y < 1) (hPQ : P = (X - C y) * Q)
    (hcoeff : ∀ i, |P.coeff i| ≤ H) :
    ∀ i, |Q.coeff i| ≤ H / (1 - y) := by
  have hd : 0 < 1 - y := sub_pos.mpr hy'
  have hH : 0 ≤ H := (abs_nonneg _).trans (hcoeff 0)
  let F := H / (1 - y)
  have hc : H + y * F = F := by
    have hf : F * (1 - y) = H := div_mul_cancel₀ H hd.ne'
    linarith only [hf]
  have aux : ∀ n i : ℕ, Q.natDegree < i + n → |Q.coeff i| ≤ F := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i from hi), abs_zero]
      exact div_nonneg hH hd.le
    | succ n ih =>
      intro i hi
      have hi' := ih (i + 1) (by omega)
      have hs : Q.coeff i = P.coeff (i + 1) + y * Q.coeff (i + 1) := by
        rw [hPQ, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, sub_add_cancel]
      calc
        |Q.coeff i| = |P.coeff (i + 1) + y * Q.coeff (i + 1)| := congrArg abs hs
        _ ≤ |P.coeff (i + 1)| + |y * Q.coeff (i + 1)| := abs_add_le _ _
        _ ≤ H + y * F := by
          rw [abs_mul, abs_of_pos hy]
          exact add_le_add (hcoeff _) (mul_le_mul_of_nonneg_left hi' hy.le)
        _ = F := hc
  intro i
  exact aux (Q.natDegree + 1) i (by omega)

private theorem weighted_roots_bound (x : ℕ → ℝ) (J : Finset ℕ) :
    ∀ (P : Polynomial ℝ) (H : ℝ), (∀ i, |P.coeff i| ≤ H) →
      Set.InjOn x (↑J : Set ℕ) →
      (∀ j ∈ J, 0 < x j ∧ x j < 1) →
      (∀ j ∈ J, P.eval (x j) = 0) →
      |P.coeff 0| * (∏ j ∈ J, (1 - x j) / x j) ≤ H := by
  induction J using Finset.induction_on with
  | empty =>
    intro P H hc _ _ _
    simpa only [Finset.prod_empty, mul_one] using hc 0
  | insert j J hj ih =>
    intro P H hc hinj hx hr
    obtain ⟨hy, hy'⟩ := hx j (Finset.mem_insert_self _ _)
    have hroot : P.IsRoot (x j) := hr j (Finset.mem_insert_self _ _)
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hcoeff := quotient_bound P Q H (x j) hy hy' hQ hc
    have hi : Set.InjOn x (↑J : Set ℕ) := by
      intro a ha b hb hab
      exact hinj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
    have hr' : ∀ i ∈ J, Q.eval (x i) = 0 := by
      intro i hmem
      have hne : x i ≠ x j := by
        intro he
        have hij : i = j :=
          hinj (Finset.mem_insert_of_mem hmem) (Finset.mem_insert_self _ _) he
        exact hj (hij ▸ hmem)
      have hp := hr i (Finset.mem_insert_of_mem hmem)
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hp
      exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
    have hb := ih Q (H / (1 - x j)) hcoeff hi
      (fun i hmem => hx i (Finset.mem_insert_of_mem hmem)) hr'
    have hconst : |P.coeff 0| = x j * |Q.coeff 0| := by
      rw [hQ, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul,
        zero_sub, abs_neg, abs_mul, abs_of_pos hy]
    rw [hconst, Finset.prod_insert hj]
    let B := ∏ i ∈ J, (1 - x i) / x i
    calc
      x j * |Q.coeff 0| * ((1 - x j) / x j * B) =
          |Q.coeff 0| * B * (x j * ((1 - x j) / x j)) := by ring
      _ = |Q.coeff 0| * B * (1 - x j) := by rw [mul_div_cancel₀ _ hy.ne']
      _ ≤ H := (le_div_iff₀ (sub_pos.mpr hy')).mp hb

theorem roots_bound (P : Polynomial ℝ) (H : ℝ)
    (hcoeff : ∀ i, |P.coeff i| ≤ H) (h0 : 1 ≤ |P.coeff 0|)
    (x : ℕ → ℝ) (J : Finset ℕ) (hinj : Set.InjOn x (↑J : Set ℕ))
    (hx : ∀ j ∈ J, 0 < x j ∧ x j < 1)
    (hr : ∀ j ∈ J, P.eval (x j) = 0) :
    (∏ j ∈ J, (1 - x j) / x j) ≤ H := by
  have hprod : 0 ≤ ∏ j ∈ J, (1 - x j) / x j :=
    Finset.prod_nonneg fun j hj =>
      div_nonneg (sub_nonneg.mpr (hx j hj).2.le) (hx j hj).1.le
  exact (le_mul_of_one_le_left hprod h0).trans
    (weighted_roots_bound x J P H hcoeff hinj hx hr)

end Secondgen.Admission.OZDIAsym.OddDensity

end
