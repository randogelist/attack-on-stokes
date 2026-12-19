import OZDI_asym.DensityOne.JetForm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Removing a maximal polynomial degree by a weighted derivative

The exponential factor is chosen to cancel the rate of the selected
label. Differentiating a positive power sends it to the preceding label,
which belongs to the same finite set by the staircase hypothesis.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

theorem stair_erase {S : Finset Index} (j : Index)
    (htop : ∀ i ∈ S, i.2 ≤ j.2) (hst : stair S) : stair (S.erase j) := by
  intro k m h
  have hm := Finset.mem_of_mem_erase h
  refine Finset.mem_erase.mpr ⟨?_, hst k m hm⟩
  intro he
  have hle : m + 1 ≤ j.2 := htop _ hm
  rw [← he] at hle
  exact Nat.not_succ_le_self m hle

private def downTerm (a : Index → ℝ) (i : Index) (x : ℝ) : ℝ :=
  (i.2 : ℝ) * a i * atom (i.1, i.2 - 1) x

private theorem down_sum (S : Finset Index) (a : Index → ℝ) (hst : stair S) (x : ℝ) :
    (∑ i ∈ S, downTerm a i x) =
      ∑ i ∈ S, (if (i.1, i.2 + 1) ∈ S then
        ((i.2 : ℝ) + 1) * a (i.1, i.2 + 1) else 0) * atom i x := by
  symm
  calc
    _ = ∑ i ∈ S.filter (fun i => (i.1, i.2 + 1) ∈ S),
        ((i.2 : ℝ) + 1) * a (i.1, i.2 + 1) * atom i x := by
      rw [Finset.sum_filter]
      simp only [ite_mul, zero_mul]
    _ = ∑ i ∈ S.filter (fun i => 0 < i.2), downTerm a i x := by
      refine Finset.sum_bij (fun (i : Index) _ => (i.1, i.2 + 1)) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, Nat.succ_pos i.2⟩
      · rintro ⟨k, m⟩ _ ⟨l, n⟩ _ he
        simpa using he
      · rintro ⟨k, m⟩ hi
        obtain ⟨hm, hpos⟩ := Finset.mem_filter.mp hi
        cases m with
        | zero => exact (Nat.not_lt_zero 0 hpos).elim
        | succ m =>
          exact ⟨(k, m), Finset.mem_filter.mpr ⟨hst k m hm, hm⟩, rfl⟩
      · rintro ⟨k, m⟩ _
        simp [downTerm]
    _ = _ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hnot
      have hzero : i.2 = 0 := Nat.eq_zero_of_not_pos
        (fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩))
      simp [downTerm, hzero]

private theorem lower_sum (S : Finset Index) (a : Index → ℝ) (k : ℕ)
    (hst : stair S) (x : ℝ) :
    jetForm S (lowerRow S a k) x =
      ∑ i ∈ S, ((rate k - rate i.1) * a i * atom i x + downTerm a i x) := by
  rw [Finset.sum_add_distrib, down_sum S a hst, ← Finset.sum_add_distrib]
  unfold jetForm
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold lowerRow
  exact add_mul _ _ _

private theorem atom_derivative (a : Index → ℝ) (k : ℕ) (i : Index) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (rate k * y) * (a i * atom i y))
      (Real.exp (rate k * x) *
        ((rate k - rate i.1) * a i * atom i x + downTerm a i x)) x := by
  have he : Real.exp (rate k * x) *
        ((rate k - rate i.1) * a i * atom i x + downTerm a i x) =
      (Real.exp (rate k * x) * rate k) * (a i * atom i x) +
        Real.exp (rate k * x) * (a i *
          (((i.2 : ℝ) * x ^ (i.2 - 1)) * Real.exp (-(rate i.1 * x)) +
            x ^ i.2 * (Real.exp (-(rate i.1 * x)) * (-rate i.1)))) := by
    simp only [downTerm, atom]
    ring
  rw [he]
  have h₁ := (hasDerivAt_const_mul (x := x) (rate k)).exp
  have h₂ := (hasDerivAt_const_mul (x := x) (rate i.1)).neg.exp
  exact h₁.mul (((hasDerivAt_pow i.2 x).mul h₂).const_mul (a i))

/-- The selected top label has zero new coefficient. Every other label
has its diagonal rate difference plus a contribution from its successor. -/
theorem jet_derivative (S : Finset Index) (a : Index → ℝ) (j : Index)
    (hj : j ∈ S) (htop : ∀ i ∈ S, i.2 ≤ j.2) (hst : stair S) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (rate j.1 * y) * jetForm S a y)
      (Real.exp (rate j.1 * x) * jetForm (S.erase j) (lowerRow S a j.1) x) x := by
  have hn : (j.1, j.2 + 1) ∉ S := fun h =>
    Nat.not_succ_le_self j.2 (htop _ h)
  have hz : lowerRow S a j.1 j = 0 := by simp [lowerRow, hn]
  have herase : jetForm (S.erase j) (lowerRow S a j.1) x =
      jetForm S (lowerRow S a j.1) x := by
    unfold jetForm
    rw [← Finset.sum_erase_add S _ hj, hz, zero_mul, add_zero]
  rw [herase, lower_sum S a j.1 hst]
  unfold jetForm
  simp only [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u := S)
    (A := fun i y => Real.exp (rate j.1 * y) * (a i * atom i y))
    (A' := fun i => Real.exp (rate j.1 * x) *
      ((rate j.1 - rate i.1) * a i * atom i x + downTerm a i x))
    (fun i _ => atom_derivative a j.1 i x)

end Secondgen.Admission.OZDIAsym.DensityOne

end
