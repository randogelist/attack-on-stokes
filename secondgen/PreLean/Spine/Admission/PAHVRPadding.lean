import PreLean.Spine.Admission.PAHVRGeometric
import PreLean.Spine.Admission.PAHVRGerm

/-!
# Padding finite jet sets

Complete each jet down to order zero at the same first coordinate. Extending
the original gradient by zero preserves the scalar response at every GP atom.
-/

namespace Secondgen.Admission

section Closure

local instance indexDecEq : DecidableEq Index := fun x y =>
  decidable_of_iff (x.1 = y.1 ∧ x.2 = y.2) Prod.ext_iff.symm

def jetClosure (I : Finset Index) : Finset Index :=
  I.biUnion fun i => (Finset.range (i.2 + 1)).image fun m => ((i.1, m) : Index)

theorem jetClosure_closed (I : Finset Index) : JetClosed (jetClosure I) := by
  intro i hi m hm
  unfold jetClosure at hi ⊢
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hij
  refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨m, ?_, rfl⟩⟩
  exact Finset.mem_range.mpr (lt_of_le_of_lt hm (Finset.mem_range.mp hk))

theorem subset_jetClosure (I : Finset Index) : I ⊆ jetClosure I := by
  intro i hi
  unfold jetClosure
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr
    ⟨i.2, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩⟩

theorem jetClosure_eq {I : Finset Index} (h : JetClosed I) : jetClosure I = I := by
  refine Finset.Subset.antisymm ?_ (subset_jetClosure I)
  intro i hi
  unfold jetClosure at hi
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hij
  exact h j hj m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

end Closure

/-- Only the original coordinates contribute to the weighted response on a larger set. -/
theorem mangoldtBeta_pad {I J : Finset Index} (h : I ⊆ J) (p : Poly) (n : ℕ) :
    mangoldtBeta I p n =
      (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) * (GP.weight n : ℂ) *
        (∑ i : J, (if i.val ∈ I then gradient p i else 0) *
          (GP.feature i.val.1 i.val.2 n : ℂ)) := by
  rw [Finset.univ_eq_attach J, J.sum_attach (fun i =>
    (if i ∈ I then gradient p i else 0) * (GP.feature i.1 i.2 n : ℂ))]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_of_subset h]
  rw [mangoldtBeta, mul_assoc]
  refine congrArg (fun z : ℂ => (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) * z) ?_
  rw [beta, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Complex.ofReal_mul, mul_left_comm]

end Secondgen.Admission
