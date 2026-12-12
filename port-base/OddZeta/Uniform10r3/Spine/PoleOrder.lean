import OddZeta.Uniform10r3.Spine.SeriesOrder
import OddZeta.Uniform10r3.Spine.InnerPoles

/-! Division at the genuine poles. All denominator differences are nonzero.
The lower bound for the numerator may vary with the two moment indices. -/
noncomputable section
namespace UniformOddZeta
open PowerSeries

namespace SeriesOrder
variable {p : ℕ} [Fact p.Prime] {H u : ℤ}

theorem remove_pow (a : ℚ) (ha : a ≠ 0) (hH : padicValRat p a ≤ H)
    (n : ℕ) (F : PowerSeries ℚ)
    (h : SeriesOrder p H u (F * (PowerSeries.C a + X)^n)) :
    SeriesOrder p H (u - (n:ℤ)*padicValRat p a) F := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero, mul_one] at h
    simpa using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc] at h
    have hh := ih (remove a ha hH h)
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, ← sub_sub]
    exact hh

theorem remove_prod {ι : Type*} (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, a i ≠ 0) (hH : ∀ i ∈ s, padicValRat p (a i) ≤ H)
    (n : ℕ) (F : PowerSeries ℚ)
    (h : SeriesOrder p H u (F * ∏ i ∈ s, (PowerSeries.C (a i) + X)^n)) :
    SeriesOrder p H (u - (n:ℤ)*(∑ i ∈ s, padicValRat p (a i))) F := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.prod_empty, mul_one] at h
    simpa using h
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm ((PowerSeries.C (a i) + X)^n), ← mul_assoc] at h
    have hh := remove_pow _ (ha i (Finset.mem_insert_self _ _))
      (hH i (Finset.mem_insert_self _ _)) n _ h
    rw [Finset.sum_insert hi, mul_add, ← sub_sub]
    exact ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hH j (Finset.mem_insert_of_mem hj)) hh

end SeriesOrder

def poleLoss (p r t : ℕ) (i : Fin (2 * poleEnd t + 1)) : ℤ :=
  (↑(cutoff r-r:ℕ):ℤ) * ∑ j ∈ Finset.univ.erase i,
    padicValRat p (innerPole t i - innerPole t j)

theorem inner_series_order {p : ℕ} [Fact p.Prime] (r t e : ℕ)
    (i : Fin (2 * poleEnd t + 1)) (H u : ℤ)
    (hH : ∀ j ∈ Finset.univ.erase i, padicValRat p (innerPole t i - innerPole t j) ≤ H)
    (h : SeriesOrder p H u
      ((Polynomial.taylor (innerPole t i) (innerNumerator r t e) : Polynomial ℚ) :
        PowerSeries ℚ)) :
    SeriesOrder p H (u - poleLoss p r t i) (innerSeries r t e i) := by
  rw [← innerSeries_mul r t e i] at h
  exact SeriesOrder.remove_prod (Finset.univ.erase i)
    (fun j => innerPole t i - innerPole t j)
    (fun j hj => sub_ne_zero.mpr ((innerPole_injective t).ne (Finset.mem_erase.mp hj).1.symm))
    hH (cutoff r-r) (innerSeries r t e i) h

theorem inner_coeff_order {p : ℕ} [Fact p.Prime] (r t e s : ℕ)
    (i : Fin (2 * poleEnd t + 1)) (H u : ℤ)
    (hH : ∀ j ∈ Finset.univ.erase i, padicValRat p (innerPole t i - innerPole t j) ≤ H)
    (h : SeriesOrder p H u
      ((Polynomial.taylor (innerPole t i) (innerNumerator r t e) : Polynomial ℚ) :
        PowerSeries ℚ))
    (hne : innerCoeff r t e s i.val ≠ 0) :
    u - poleLoss p r t i - (↑(cutoff r - 1 - s : ℕ):ℤ)*H ≤
      padicValRat p (innerCoeff r t e s i.val) := by
  simp only [innerCoeff, dif_pos i.isLt, Fin.eta] at hne ⊢
  exact inner_series_order r t e i H u hH h _ hne

#print axioms UniformOddZeta.inner_coeff_order
end UniformOddZeta
