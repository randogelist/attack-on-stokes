import OZDI_asym.DensityOne.PrimeControl
import OZDI_asym.DensityOne.MinorBound
import OZDI_asym.DensityOne.QuantPrimeBounds

/-!
# Recover a linear combination of jet coefficients from a prime minor

The sample matrix has real entries. Applying Cramer's rule to its
transpose produces real left-inverse rows. Their complex lifts recover
the coefficients of arbitrary complex linear combinations.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open scoped Matrix

def primeMinor (t : ℕ) (p : ↥(grid t) → Nat.Primes) : Matrix ↥(grid t) ↥(grid t) ℝ :=
  Matrix.of fun i j => (jetAF j.val (p i).val).re

private theorem jet_real (j : Index) (n : ℕ) :
    ((jetAF j n).re : ℂ) = jetAF j n := by
  cases n with
  | zero => simp
  | succ n =>
    change ((jetAF j (n + 1)).re : ℂ) = jetAF j (n + 1)
    rw [jetAF_succ, Complex.ofReal_re]

theorem primeMinor_entry {t : ℕ} (p : ↥(grid t) → Nat.Primes) (i j : ↥(grid t)) :
    ((primeMinor t p i j : ℝ) : ℂ) = jetAF j.val (p i).val :=
  jet_real _ _

private theorem prime_cramer {ι : Type} [Fintype ι] [DecidableEq ι] {H C : ℝ}
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (hA : A.det ≠ 0)
    (ha : ∀ i j, |A i j| ≤ H) (hv : ∀ j, |v j| ≤ H)
    (hloss : (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) *
      H ^ Fintype.card ι ≤ C * |A.det|) :
    ∃ z : ι → ℝ, (∀ j, (∑ i, z i * A i j) = v j) ∧ (∑ i, |z i|) ≤ C := by
  let y := Aᵀ.cramer v
  have hy (j : ι) : (∑ i, A i j * y i) = A.det * v j := by
    have h := congrFun (Matrix.mulVec_cramer Aᵀ v) j
    simpa only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, Matrix.det_transpose,
      Pi.smul_apply, smul_eq_mul, y] using h
  have hb (i : ι) : |y i| ≤ ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι := by
    unfold y
    rw [Matrix.cramer_transpose_apply]
    apply abs_det_le_of_entries
    intro j k
    rw [Matrix.updateRow_apply]
    split
    · exact hv k
    · exact ha j k
  refine ⟨fun i => y i / A.det, ?_, ?_⟩
  · intro j
    calc
      _ = (∑ i, A i j * y i) / A.det := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_mul_eq_mul_div, mul_comm (y i)]
      _ = _ := by rw [hy, mul_comm A.det, mul_div_cancel_right₀ _ hA]
  · simp only [abs_div]
    rw [← Finset.sum_div, div_le_iff₀ (abs_pos.mpr hA)]
    calc
      _ ≤ ∑ _i : ι, ((Fintype.card ι).factorial : ℝ) * H ^ Fintype.card ι :=
        Finset.sum_le_sum fun i _ => hb i
      _ = (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial : ℝ) *
          H ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := hloss

/-- All quantitative loss is explicit in the determinant inequality. -/
theorem primeControl_of_minor {t q : ℕ} {C : ℝ}
    (p : ↥(grid t) → Nat.Primes) (hp : ∀ i, (p i).val ≤ q)
    (hdet : (primeMinor t p).det ≠ 0)
    (hloss : ((grid t).card : ℝ) * ((grid t).card.factorial : ℝ) *
      (t.factorial : ℝ) ^ (grid t).card ≤ C * |(primeMinor t p).det|) :
    PrimeControl t q C := by
  have ha (i j : ↥(grid t)) : |primeMinor t p i j| ≤ (t.factorial : ℝ) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, primeMinor_entry]
    exact jet_point_bound j.val j.property _
  let v (j : Index) (k : ↥(grid t)) : ℝ := if j = k.val then 1 else 0
  have hv (j : Index) (k : ↥(grid t)) : |v j k| ≤ (t.factorial : ℝ) := by
    unfold v
    split
    · rw [abs_one]
      exact Nat.one_le_cast.mpr (Nat.factorial_pos t)
    · rw [abs_zero]
      exact Nat.cast_nonneg _
  have hw (j : Index) := prime_cramer (C := C) (primeMinor t p) (v j) hdet ha (hv j)
    (by simpa only [Fintype.card_coe] using hloss)
  let L (j : Index) (i : ↥(grid t)) : ℂ := ((hw j).choose i : ℂ)
  refine primeControl_of_weights p hp L ?_ ?_
  · intro j _
    simpa only [L, Complex.norm_real, Real.norm_eq_abs] using (hw j).choose_spec.2
  · intro j _ k hk
    have h := congrArg Complex.ofReal ((hw j).choose_spec.1 ⟨k, hk⟩)
    simpa only [L, Complex.ofReal_sum, Complex.ofReal_mul, primeMinor_entry, v,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using h

end Secondgen.Admission.OZDIAsym.DensityOne

end
