import LanglandsAssembly.GrandRHNativeCircle

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace GrandRHHVRTransferCollapse

open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHNativeCircle

/-!
# HVR-transfer collapse to native Toeplitz / weighted-L2 positivity

The abstract HVR Bernstein endpoint carries
`variation_one : ∀ N, actualVariation N = 1`.
Consequently the lower bound appearing in `HVRTransfer` is exactly the
ordinary Toeplitz positivity inequality.  No root-scale or spectral-radius
field is needed for this equivalence.
-/

/-- Ordinary Toeplitz positivity supplies the HVR transfer condition for
every `HVRBernsteinGrowth` object, because its actual variation is one. -/
theorem hvrTransfer_of_positiveToeplitz
    (V : HVRBernsteinGrowth) (c : ℕ → ℂ)
    (h : PositiveToeplitz c) :
    HVRTransfer V c := by
  intro b hb
  obtain ⟨M, hM, hToeplitz⟩ := h b hb
  refine ⟨M, hM, ?_⟩
  intro S x
  have hx := hToeplitz S x
  rw [V.variation_one S.card]
  nlinarith

/-- HVR transfer is exactly ordinary Toeplitz positivity. -/
theorem hvrTransfer_iff_positiveToeplitz
    (V : HVRBernsteinGrowth) (c : ℕ → ℂ) :
    HVRTransfer V c ↔ PositiveToeplitz c := by
  constructor
  · exact positiveToeplitz_of_hvrTransfer V c
  · exact hvrTransfer_of_positiveToeplitz V c

/-- Datumwise HVR transfer is exactly the native weighted-L2 criterion. -/
theorem automorphicHVRTransfer_iff_weightedL2
    (A : AutomorphicData) (V : HVRBernsteinGrowth) :
    AutomorphicHVRTransfer A V ↔ AutomorphicWeightedL2 A := by
  constructor
  · intro h D
    exact (positiveToeplitz_iff_weightedL2 (finitePrimeLaguerre A D)).mp
      ((hvrTransfer_iff_positiveToeplitz V (finitePrimeLaguerre A D)).mp (h D))
  · intro h D
    exact (hvrTransfer_iff_positiveToeplitz V (finitePrimeLaguerre A D)).mpr
      ((positiveToeplitz_iff_weightedL2 (finitePrimeLaguerre A D)).mpr (h D))

/-- The registered historical HVR transfer therefore has exactly the same
mathematical content as automorphic weighted-L2 positivity. -/
theorem registeredAutomorphicHVRTransfer_iff_weightedL2
    (A : AutomorphicData) :
    AutomorphicHVRTransfer A registeredHVR ↔ AutomorphicWeightedL2 A :=
  automorphicHVRTransfer_iff_weightedL2 A registeredHVR

end GrandRHHVRTransferCollapse
end LanglandsAssembly
