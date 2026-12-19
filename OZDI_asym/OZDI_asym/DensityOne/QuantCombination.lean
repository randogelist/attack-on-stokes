import OZDI_asym.DensityOne.MonoDegree

/-!
# A complex coefficient row as a test on the same square

Only the monomial labels in monoCols are used. Decoding those labels
is injective on the chosen set, so a specified coefficient is recovered
even when the other coordinates of the row vanish.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def testOfRow (t : ℕ) (w : ℕ → ℂ) : Test :=
  ∑ j ∈ monoCols t, w j • monoBasis j

theorem row_support (t : ℕ) (w : ℕ → ℂ) :
    (testOfRow t w).support ⊆ colExps t := by
  unfold testOfRow
  refine Finset.Subset.trans MvPolynomial.support_sum ?_
  intro e he
  obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp he
  have hm : e ∈ (monoBasis j).support := MvPolynomial.support_smul hj'
  unfold monoBasis colTest at hm
  have heq : e = monoExp j :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  rw [heq]
  exact monoExp_mem hj

theorem row_degree (t : ℕ) (w : ℕ → ℂ) : (testOfRow t w).totalDegree ≤ t := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le ?_
  intro e he
  exact (colExps_bounds (row_support t w he)).2

theorem row_grid (t : ℕ) (w : ℕ → ℂ) : (testOfRow t w).vars ⊆ grid t := by
  intro i hi
  obtain ⟨e, he, hi'⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  obtain ⟨h₁, h₂⟩ := (colExps_bounds (row_support t w he)).1 i hi'
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₁),
    Finset.mem_range.mpr (Nat.lt_succ_of_le h₂)⟩

private theorem encode_monoExp_of_mem {t j : ℕ} (hj : j ∈ monoCols t) :
    Encodable.encode (monoExp j) = j := by
  rw [monoCols] at hj
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
  rw [monoExp_encode]

theorem row_coeff (t : ℕ) (w : ℕ → ℂ) (j : ℕ) (hj : j ∈ monoCols t) :
    (testOfRow t w).coeff (monoExp j) = w j := by
  rw [testOfRow, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem j hj]
  · rw [MvPolynomial.coeff_smul, monoBasis, colTest, MvPolynomial.coeff_monomial,
      if_pos rfl, smul_eq_mul, mul_one]
  · intro k hk hkj
    have hne : monoExp k ≠ monoExp j := by
      intro heq
      exact hkj ((encode_monoExp_of_mem hk).symm.trans
        ((congrArg Encodable.encode heq).trans (encode_monoExp_of_mem hj)))
    rw [MvPolynomial.coeff_smul, monoBasis, colTest, MvPolynomial.coeff_monomial,
      if_neg hne, smul_zero]

theorem row_dirichlet (t : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    coefficients (testOfRow t w) (n + 1) =
      ∑ j ∈ monoCols t, w j * coefficients (monoBasis j) (n + 1) := by
  have hinj : Function.Injective (Encodable.encode : (Index →₀ ℕ) → ℕ) :=
    Encodable.encode_injective
  calc
    _ = ∑ j ∈ monoCols t, (testOfRow t w).coeff (monoExp j) *
        coefficients (monoBasis j) (n + 1) := by
      rw [coefficients_colExps (row_support t w) n, monoCols, Finset.sum_image hinj.injOn]
      simp only [monoBasis, monoExp_encode]
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [row_coeff t w j hj]

end Secondgen.Admission.OZDIAsym.DensityOne

end
