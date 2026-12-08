import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX01_WX02.Supplication_05_CoordinateKernel_uncompiled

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

/-!
Stable quantitative endpoint extensions. Existing WX01_NATIVE_INPUT and
WX01_NATIVE_CONSTRUCTION signatures are preserved. Downstream users can
import this module alone rather than the individual proof files.
-/
theorem WX01_EXACT_KERNEL (P : PrimeFamily) (p : PrimeIndex P)
    (h : ℕ) (hK : p.val ≤ 7*h) (v : Coeff h) :
    residueKernel P (WX01_constructed P) p h v ↔
      ∀ j : Fin (7*h+1), WX01.scale p.val (7*h) ∣ j.val → v j = 0 :=
  WX01.constructed_kernel_iff_coordinate P p h hK v

theorem WX01_EXACT_RANK (P : PrimeFamily) (p : PrimeIndex P)
    (h : ℕ) (hK : p.val ≤ 7*h) :
    ((WX01_constructed P).residueMatrix p h).rank =
      (7*h) / WX01.scale p.val (7*h) + 1 :=
  WX01.matrix_rank_exact (P.prime_mem p.val p.property) hK

theorem WX01_EXACT_NULLITY (P : PrimeFamily) (p : PrimeIndex P)
    (h : ℕ) (hK : p.val ≤ 7*h) :
    Module.finrank ℚ (WX01.residueSubspace P (WX01_constructed P) p h) =
      7*h - (7*h) / WX01.scale p.val (7*h) := by
  have hr := WX01_EXACT_RANK P p h hK
  have hn := WX01.residue_rank_nullity P (WX01_constructed P) p h
  omega

/-- Sharp rank-based intersection estimate for a rational subspace. -/
theorem WX01_INTERSECTION_EXACT_LOWER (P : PrimeFamily) (p : PrimeIndex P)
    (h : ℕ) (hK : p.val ≤ 7*h) (V : Submodule ℚ (Coeff h)) :
    Module.finrank ℚ V - ((7*h) / WX01.scale p.val (7*h) + 1) ≤
      Module.finrank ℚ (V ⊓ WX01.residueSubspace P (WX01_constructed P) p h) := by
  let C := WX01.residueSubspace P (WX01_constructed P) p h
  have hr := WX01_EXACT_RANK P p h hK
  have hn : ((WX01_constructed P).residueMatrix p h).rank +
      Module.finrank ℚ C = 7*h+1 :=
    WX01.residue_rank_nullity P (WX01_constructed P) p h
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V C
  have hsup : Module.finrank ℚ (V ⊔ C : Submodule ℚ (Coeff h)) ≤ 7*h+1 := by
    simpa [Coeff, Module.finrank_pi] using
      (Submodule.finrank_le (V ⊔ C : Submodule ℚ (Coeff h)))
  change Module.finrank ℚ V - ((7*h) / WX01.scale p.val (7*h) + 1) ≤
    Module.finrank ℚ (V ⊓ C : Submodule ℚ (Coeff h))
  omega

end NumberTheory.FrontdoorSpecialisation1
