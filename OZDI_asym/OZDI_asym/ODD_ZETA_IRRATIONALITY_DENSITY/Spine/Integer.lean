import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic

/-! Remove powers of X from the integer polynomial while retaining its height as an upper bound. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

/-- Maximum absolute value of the integer coefficients, zero for the zero polynomial. -/
def height (P : Polynomial ℤ) : ℝ :=
  (P.support.sup (fun i => (P.coeff i).natAbs) : ℕ)

theorem coeff_le_height (P : Polynomial ℤ) (i : ℕ) :
    |(P.coeff i : ℝ)| ≤ height P := by
  have hn : (P.coeff i).natAbs ≤ P.support.sup (fun j => (P.coeff j).natAbs) := by
    by_cases hi : i ∈ P.support
    · exact Finset.le_sup (f := fun j => (P.coeff j).natAbs) hi
    · rw [Polynomial.notMem_support_iff.mp hi, Int.natAbs_zero]
      exact Nat.zero_le _
  have hr : ((P.coeff i).natAbs : ℝ) ≤ height P := Nat.cast_le.mpr hn
  rwa [Nat.cast_natAbs, Int.cast_abs] at hr

theorem normalize_poly (P : Polynomial ℤ) (hp : P ≠ 0) :
    ∃ Q : Polynomial ℝ, (∀ i, |Q.coeff i| ≤ height P) ∧
      1 ≤ |Q.coeff 0| ∧
      ∀ x : ℝ, x ≠ 0 → P.eval₂ (Int.castRingHom ℝ) x = 0 → Q.eval x = 0 := by
  let d := P.natTrailingDegree
  have hd : (Polynomial.X : Polynomial ℤ) ^ d ∣ P :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hi =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨R, hR⟩ := hd
  have hc (i : ℕ) : R.coeff i = P.coeff (i + d) :=
    ((congrArg (fun p : Polynomial ℤ => p.coeff (i + d)) hR).trans
      (Polynomial.coeff_X_pow_mul R d i)).symm
  have h0 : R.coeff 0 ≠ 0 := by
    rw [hc 0, Nat.zero_add]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  refine ⟨R.map (Int.castRingHom ℝ), ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_map]
    change |(R.coeff i : ℝ)| ≤ height P
    rw [hc i]
    exact coeff_le_height P (i + d)
  · rw [Polynomial.coeff_map]
    change 1 ≤ |(R.coeff 0 : ℝ)|
    have hn : (1 : ℕ) ≤ (R.coeff 0).natAbs := Int.natAbs_pos.mpr h0
    have hr : ((1 : ℕ) : ℝ) ≤ ((R.coeff 0).natAbs : ℝ) := Nat.cast_le.mpr hn
    rwa [Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] at hr
  · intro x hx hr
    rw [Polynomial.eval_map]
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hr
    exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hx)

theorem one_le_height (P : Polynomial ℤ) (hp : P ≠ 0) : 1 ≤ height P := by
  obtain ⟨Q, hc, h0, _⟩ := normalize_poly P hp
  exact h0.trans (hc 0)

end Secondgen.Admission.OZDIAsym.OddDensity

end
