import FRONTDOOR_SPECIALISATION_1.WX_PADIC_RESIDUE_MAP.Kernel_uncompiled

/-!
WX01.8. The constructed input uses the exact existing WX_PADIC_RESIDUE_MAP
type and rational coefficient carrier. Source identity, deepest-layer
valuation, nontriviality, rank, kernel, and real extension have separate
proof bodies. The prime-family parameter is the original one.
-/
noncomputable section
namespace NumberTheory.FrontdoorSpecialisation1

/-- The selected zero-residue-class construction of the existing WX01 input. -/
def WX01_constructed (P : PrimeFamily) : WX_PADIC_RESIDUE_MAP P :=
  WX01.constructed P

/-- Exposed source-derived endpoint, with the exact rank and kernel
interfaces needed by the next step. This is not a WX02 positivity
or a WX04 prime-sensitive spectral limit theorem. -/
theorem WX01_NATIVE_CONSTRUCTION (P : PrimeFamily) :
    ∃ W : WX_PADIC_RESIDUE_MAP P, ∀ (p : PrimeIndex P) (h : ℕ),
      (W.residueMatrix p h).rank ≤ p.val ∧
      7*h+1-p.val ≤ Module.finrank ℚ (WX01.residueSubspace P W p h) ∧
      (p.val ≤ 7*h → ∃ (i : Fin (W.rowCount p h)) (j : Fin (7*h+1)),
        W.residueMatrix p h i j ≠ 0) ∧
      (LinearMap.ker (WX01.realMatrix (W.residueMatrix p h)).mulVecLin =
        Submodule.span ℝ
          (WX01.castVector '' (↑(LinearMap.ker (W.residueMatrix p h).mulVecLin) :
            Set (Coeff h)))) ∧
      (∀ V : Submodule ℚ (Coeff h),
        Module.finrank ℚ V - p.val ≤
          Module.finrank ℚ (V ⊓ WX01.residueSubspace P W p h)) := by
  refine ⟨WX01_constructed P, ?_⟩
  intro p h
  refine ⟨WX01.constructed_rank_le_prime P p h,
    WX01.constructed_kernel_dim_lower P p h, ?_,
    WX01.realKernel_eq_span ((WX01_constructed P).residueMatrix p h),
    WX01.intersection_dim_lower P p h⟩
  intro hK
  exact WX01.matrix_nonzero_of_prime_le (P.prime_mem p.val p.property) hK

/-- The existing WX01 record is inhabited without a new research premise
for this explicitly selected source interpretation. -/
theorem WX01_NATIVE_INPUT (P : PrimeFamily) :
    Nonempty (WX_PADIC_RESIDUE_MAP P) :=
  ⟨WX01_constructed P⟩

end NumberTheory.FrontdoorSpecialisation1
