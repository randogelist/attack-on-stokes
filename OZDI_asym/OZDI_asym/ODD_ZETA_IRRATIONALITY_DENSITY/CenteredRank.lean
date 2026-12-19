import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.RankStability
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.OmittedAnchors
import Mathlib.Algebra.Module.LinearMap.Rat

/-! Transfer the Ball–Rivoal rank hypothesis to real centered coordinates. -/

noncomputable section

namespace Secondgen.Admission.Anchored

open OZDIAsym.OddDensity

theorem centered_infiniteRank (hBR : CX_BR) : InfiniteRank centered := by
  let V := Submodule.span ℚ (Set.range centered)
  let embed : ℝ →ₗ[ℚ] ℂ := Complex.ofRealHom.toAddMonoidHom.toRatLinearMap
  let W := V.map embed ⊔ Submodule.span ℚ ({1} : Set ℂ)
  intro hfin
  let _ : FiniteDimensional ℚ V := hfin
  have hW : FiniteDimensional ℚ W := by
    unfold W
    infer_instance
  obtain ⟨k, _, hout⟩ := hBR.cofinal_escape W hW 0
  apply hout
  have hc : (centered k : ℂ) ∈ W := by
    apply Submodule.mem_sup_left
    exact Submodule.mem_map.mpr ⟨centered k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  have h1 : (1 : ℂ) ∈ W :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  change Z k ∈ W
  rw [centered_Z] at hc
  simpa only [sub_add_cancel] using W.add_mem hc h1

end Secondgen.Admission.Anchored

end
