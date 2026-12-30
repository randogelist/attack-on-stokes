import CollatzDeltaOne.Positive.Single.Stopped.main
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Cover
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Projection

/-!
Preserve the exact quantitative target. Selection uses only the finite
steering data and the mean of the stopped mass. The Fourier estimates
are then needed at that one site.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer
open Filter CollatzDeltaOne.Positive.Single.Steering
set_option autoImplicit false
set_option maxHeartbeats 1500000

def site (h : Laws) : ℕ := Classical.choose (seed_of_cover (cover h))

theorem site_spec (h : Laws) :
    site h ∈ Inverse.layer (Q*L) ∧ 92/1000 ≤ stopped (site h) Q :=
  Classical.choose_spec (seed_of_cover (cover h))

theorem site_criteria (h : Laws) (hf : FourierPairingBounds (stopped (site h))) :
    ∃ b e : ℝ, Reserve.Comparison (stopped (site h) Q) b e ∧
      ∀ᶠ j in Filter.atTop, Reserve.Comparison (2*b-stopped (site h) j) b e :=
  nc113_signs (local_of_pairing (stopped_nonneg _) (pairing_of_fourier hf))

theorem main (h : Laws) (hf : FourierPairingBounds (stopped (site h))) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨hy,hg⟩ := site_spec h
  exact of_site hy (heavy_before le_rfl _) ((by norm_num : (91:ℝ)/1000 ≤ 92/1000).trans hg)
    (pairing_of_fourier hf)

#print axioms mass_parseval
#print axioms retained_bound
#print axioms site_spec
#print axioms site_criteria
#print axioms main

end CollatzDeltaOne.Positive.Single.Stopped.Transfer
end
