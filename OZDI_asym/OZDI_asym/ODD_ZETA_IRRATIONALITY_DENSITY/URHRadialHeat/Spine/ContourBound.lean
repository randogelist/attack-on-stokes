import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Contour
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
The estimate in (102.3) is indexed by the actual zero-dilation pairs.
At a positive cut, entirety and Euler nonvanishing give a finite index
set. The proof constructs its enumeration, including the empty case.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter

/-- Each pair contributes separately, even when two image poles coincide. -/
def residueSeries (Q : ℂ → ℂ) (δ : ℝ) (n : ℕ) : ℂ :=
  ∑' x : Above Q δ, (residueMass Q x.val : ℂ) *
    Complex.exp (((n : ℝ) : ℂ) * imagePole x.val)

/-- The integer-time contour estimate, with no choice of enumeration as input. -/
def ContourBound (Q : ℂ → ℂ) (P : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ∉ heights Q →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖(P n : ℂ) + residueSeries Q δ n‖ ≤ C * Real.exp (δ * (n : ℝ))

variable {Q : ℂ → ℂ} {P : ℕ → ℝ}

theorem oscillation_eq_residueSeries {δ : ℝ} {b : ℕ} (e : Fin b ≃ Above Q δ) (n : ℕ) :
    oscillation e n = residueSeries Q δ n := by
  have h := e.tsum_eq (fun x : Above Q δ => (residueMass Q x.val : ℂ) *
    Complex.exp (((n : ℝ) : ℂ) * imagePole x.val))
  rw [tsum_fintype] at h
  exact h

theorem ContourBound.contour (h : ContourBound Q P) (ha : Differentiable ℂ Q)
    (hu : ∀ ρ : ℂ, 1 < ρ.re → Q ρ ≠ 0) : Contour Q P := by
  intro δ hd hoff
  have hf : Finite (Above Q δ) := (finite_pairs ha hu hd).to_subtype
  obtain ⟨b, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp hf
  obtain ⟨C, hC, hE⟩ := h δ hd hoff
  refine ⟨⟨b, e.symm, C, hC, ?_⟩⟩
  filter_upwards [hE] with n hn
  rw [oscillation_eq_residueSeries]
  exact hn

theorem Contour.bound (h : Contour Q P) : ContourBound Q P := by
  intro δ hd hoff
  obtain ⟨w⟩ := h δ hd hoff
  obtain ⟨C, hC, hE⟩ := w.estimate
  refine ⟨C, hC, ?_⟩
  filter_upwards [hE] with n hn
  rw [oscillation_eq_residueSeries] at hn
  exact hn

#print axioms ContourBound.contour
#print axioms Contour.bound

end Secondgen.Admission.OddURH.RadialHeat

end
