import CollatzDeltaOne.Positive.Single.Stopped.main
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Basis
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Mask

/-!
The selected site is independent of every later comparison. The only
analytic input is the masked local pairing at this specific site.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference
open Filter CollatzDeltaOne.Positive.Single.Steering
set_option autoImplicit false
set_option maxHeartbeats 1500000

def site : ℕ := Classical.choose (seed_of_cover difference_cover)

theorem site_spec : site ∈ Inverse.layer (Q*L) ∧ 92/1000 ≤ stopped site Q :=
  Classical.choose_spec (seed_of_cover difference_cover)

theorem heavy_seed : site ∈ Inverse.layer (Q*L) ∧
    64 * weight ≤ Inverse.factor (Q*L) site ∧ 91/1000 ≤ stopped site Q :=
  ⟨site_spec.1, heavy_before le_rfl site, (by norm_num : (91:ℝ)/1000 ≤ 92/1000).trans site_spec.2⟩

theorem tail : ∀ᶠ j in atTop,
    stopped site j ≤ band j site + (6*(3/4:ℝ)^16)^j := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  exact stopped_tail hj (Inverse.layer_positive site_spec.1)

theorem signs (h : MaskedPairingBounds (stopped site)) :
    ∃ b e : ℝ, Reserve.Comparison (stopped site Q) b e ∧
      ∀ᶠ j in atTop, Reserve.Comparison (2*b-stopped site j) b e :=
  nc113_signs (local_of_pairing (stopped_nonneg site)
    (pairing_of_fourier (fourier_of_masked h)))

theorem main (h : MaskedPairingBounds (stopped site)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨hy,hf,hg⟩ := heavy_seed
  obtain ⟨b,e,h₁,h₂⟩ := signs h
  exact CollatzDeltaOne.Positive.Single.main hy hf (stopped site) b e hg h₁ h₂ tail

#print axioms lift_pair
#print axioms growth
#print axioms difference_cover
#print axioms heavy_seed
#print axioms tail
#print axioms signs
#print axioms main

end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference
end
