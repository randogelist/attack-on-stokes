import NOWHERE_DENSE_SPECTRAL_SET.PFunctionalSwitch

/-! DualGP finite rational correction budget. In contrast to a real
normal-equation solution, this is a universal lower certificate on the
number of Boolean changes. Rows may be cardinality or exact spectral
residue equations. It does not assert existence of an integer solution. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators

variable {R C : Type}

def maskRowSum (U : Finset C) (M : R → C → ℚ)
    (h : C → ℚ) (i : R) : ℚ := ∑ j ∈ U, M i j * h j

def dualColumn (V : Finset R) (M : R → C → ℚ)
    (z : R → ℚ) (j : C) : ℚ := ∑ i ∈ V, M i j * z i

def dualMaskBudget (V : Finset R) (U : Finset C) (M : R → C → ℚ)
    (b z : R → ℚ) : ℚ :=
  2 * (∑ i ∈ V, z i * b i) - ∑ j ∈ U, (dualColumn V M z j)^2

/-- Finite transpose identity, with no nonsingularity assumption. -/
theorem NDS_dual_mask_pairing (V : Finset R) (U : Finset C) (M : R → C → ℚ)
    (h : C → ℚ) (z : R → ℚ) :
    (∑ j ∈ U, h j * dualColumn V M z j) =
      ∑ i ∈ V, z i * maskRowSum U M h i := by
  unfold dualColumn maskRowSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact rational certificate of minimum correction energy. Every
dual vector is valid, including singular and underdetermined systems. -/
theorem NDS_dualMask_lower (V : Finset R) (U : Finset C) (M : R → C → ℚ)
    (h : C → ℚ) (b z : R → ℚ)
    (he : ∀ i ∈ V, maskRowSum U M h i = b i) :
    dualMaskBudget V U M b z ≤ ∑ j ∈ U, (h j)^2 := by
  have hh : (∑ i ∈ V, z i * maskRowSum U M h i) =
      ∑ i ∈ V, z i * b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i hi]
  have hs : (∑ j ∈ U, (2 * (h j * dualColumn V M z j) -
      (dualColumn V M z j)^2)) ≤ ∑ j ∈ U, (h j)^2 := by
    apply Finset.sum_le_sum
    intro j _
    nlinarith [sq_nonneg (h j - dualColumn V M z j)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, NDS_dual_mask_pairing, hh] at hs
  exact hs

/-- The arithmetic cost is exactly the number of sites that flip. -/
def maskChangeCount {d : ℕ} (U A B : Finset (GridIndex d)) : ℚ :=
  ∑ a ∈ U, if (a ∈ A ↔ a ∈ B) then 0 else 1

theorem NDS_boolean_delta_energy {d : ℕ}
    (U A B : Finset (GridIndex d)) :
    (∑ a ∈ U, (maskIndicator B a - maskIndicator A a)^2) =
      maskChangeCount U A B := by
  classical
  unfold maskChangeCount
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;>
    norm_num [maskIndicator,ha,hb]

/-- At fixed spectrum, any violated dual budget eliminates this candidate
regardless of how the free Boolean coordinates are filled. -/
theorem NDS_boolean_dual_obstruction {d : ℕ}
    (V : Finset R) (U A B : Finset (GridIndex d))
    (M : R → GridIndex d → ℚ) (b z : R → ℚ) (K : ℚ)
    (he : ∀ i ∈ V, maskRowSum U M
      (fun a => maskIndicator B a - maskIndicator A a) i = b i)
    (hcost : maskChangeCount U A B ≤ K) :
    dualMaskBudget V U M b z ≤ K := by
  have h := NDS_dualMask_lower V U M _ b z he
  rw [NDS_boolean_delta_energy] at h
  exact h.trans hcost

/-- Subtracting two exact mask constraints produces the correction
residual, not an independent extra hypothesis. -/
theorem NDS_maskRow_delta {d : ℕ} (U A B : Finset (GridIndex d))
    (M : R → GridIndex d → ℚ) (i : R) :
    maskRowSum U M (fun a => maskIndicator B a - maskIndicator A a) i =
      maskRowSum U M (maskIndicator B) i -
        maskRowSum U M (maskIndicator A) i := by
  simp only [maskRowSum,mul_sub,Finset.sum_sub_distrib]

/-- Exact integer-valued ternary residue-difference rows. For a spectral
mask the two rows r=0,1 compare their histogram with residue 2. -/
def ternaryMaskRow {d : ℕ} (l l' : GridIndex d) (r : Fin 2)
    (a : GridIndex d) : ℚ :=
  (if gridExponent 3 a l l' % 3 = r.val then 1 else 0) -
    (if gridExponent 3 a l l' % 3 = 2 then 1 else 0)

/-- If rows are prescribed for the new mask, the old mask determines
the exact residual in the dual lower bound. -/
theorem NDS_boolean_budget_of_rows {d : ℕ}
    (V : Finset R) (U A B : Finset (GridIndex d))
    (M : R → GridIndex d → ℚ) (t z : R → ℚ)
    (he : ∀ i ∈ V, maskRowSum U M (maskIndicator B) i = t i) :
    dualMaskBudget V U M (fun i => t i - maskRowSum U M (maskIndicator A) i) z
      ≤ maskChangeCount U A B := by
  apply NDS_boolean_dual_obstruction V U A B M _ z _ ?_ le_rfl
  intro i hi
  rw [NDS_maskRow_delta,he i hi]

#print axioms NDS_dual_mask_pairing
#print axioms NDS_dualMask_lower
#print axioms NDS_boolean_delta_energy
#print axioms NDS_boolean_dual_obstruction
#print axioms NDS_maskRow_delta
#print axioms NDS_boolean_budget_of_rows

end NowhereDenseSpectralNative
