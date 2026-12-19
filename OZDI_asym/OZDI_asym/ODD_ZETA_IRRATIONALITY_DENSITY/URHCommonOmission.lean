import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.OmittedAnchors

/-! One omitted site for all the tests in a prescribed finite prefix. -/

noncomputable section

namespace Secondgen.Admission.Anchored

open MvPolynomial

private theorem common_centered_mem (W : Submodule ℚ ℂ) (h1 : (1 : ℂ) ∈ W)
    {j : ℕ} (hj : Z j ∈ W) : evalP (brCentered j) ∈ W := by
  let a : ℚ := 8 * 4 ^ j
  have hc : algebraMap ℚ ℂ (-(a + 1)) ∈ W := by
    simpa only [Algebra.smul_def, mul_one] using W.smul_mem (-(a + 1)) h1
  rw [brCentered, brExtension, map_add, map_mul, evalP, aeval_C, aeval_X, aeval_C,
    ← Algebra.smul_def]
  exact W.add_mem (W.smul_mem a hj) hc

/-- At stage M, a single omission beyond B M works simultaneously for every
target in the prefix. The prescribed bounds need not be monotone. -/
theorem common_omission (hBR : CX_BR) (B : ℕ → ℕ) :
    ∃ σ : ℕ → ℕ, BRTraceSchedule σ ∧ ∀ M : ℕ, B M < σ M ∧
      (∀ k : ℕ, k ≤ B M → (OutsideQ (Z k) ↔ tailTest k (σ M))) := by
  let W (M : ℕ) := Submodule.span ℚ (insert (1 : ℂ) (Z '' Set.Iic (B M)))
  have hW (M : ℕ) : FiniteDimensional ℚ (W M) :=
    FiniteDimensional.span_of_finite ℚ (((Set.finite_Iic (B M)).image Z).insert 1)
  obtain ⟨σ, s, havoid, _⟩ :=
    hBR.exists_trace_schedule W hW (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨σ, s, ?_⟩
  intro M
  have hone : (1 : ℂ) ∈ W M := Submodule.subset_span (Set.mem_insert _ _)
  have hmem (k : ℕ) (hk : k ≤ B M) : Z k ∈ W M :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩)
  have hescape : Z (σ M) ∉ W M :=
    fun hm => (havoid M).2 (common_centered_mem (W M) hone hm)
  have hlate : B M < σ M := lt_of_not_ge (fun hle => hescape (hmem _ hle))
  refine ⟨hlate, ?_⟩
  intro k hk
  have hkn := lt_of_le_of_lt hk hlate
  refine ⟨fun hx => ?_, outside_of_tailTest hkn⟩
  apply (tailTest_iff hkn).mpr
  exact mix_free (free_of_escape hx (W M) hone (hmem k hk) hescape) (slope_ne hkn)

#print axioms common_omission

end Secondgen.Admission.Anchored

end
