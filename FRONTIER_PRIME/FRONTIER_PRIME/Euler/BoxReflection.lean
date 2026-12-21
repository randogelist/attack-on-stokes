import Mathlib

/-! Reflection about any translated center preserves the average of a
periodic function. No equality on the faces of the chosen box is needed. -/
namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false

theorem box_reflection {ι : Type} [Fintype ι]
    {L : Submodule ℤ (ι → ℝ)} [Countable L]
    {S : Set (ι → ℝ)} (hS : IsAddFundamentalDomain L S volume)
    (f : (ι → ℝ) → ℝ) (hf : ∀ (g : L) (x : ι → ℝ), f (g +ᵥ x) = f x)
    (b : ι → ℝ) :
    (∫ x in S, f (b - x)) = ∫ x in S, f x := by
  let D := fun x : ι → ℝ => b - x
  have hp : MeasurePreserving D volume volume := measurePreserving_sub_left volume b
  have hd : MeasurableEmbedding D := hp.measurable.measurableEmbedding
    (show Function.Injective D from fun x y h => by
      change b - x = b - y at h
      simpa only [sub_sub_cancel] using congrArg (fun z => b - z) h)
  have ht : IsAddFundamentalDomain L (D ⁻¹' S) volume := by
    refine hS.preimage_of_equiv hp.quasiMeasurePreserving (Equiv.neg L).bijective ?_
    intro g x
    change b - (-(g : ι → ℝ) + x) = (g : ι → ℝ) + (b - x)
    abel
  have he : D ⁻¹' (D ⁻¹' S) = S := by
    ext x
    simp [D]
  have h := hp.setIntegral_preimage_emb hd f (D ⁻¹' S)
  rw [he] at h
  exact h.trans (ht.setIntegral_eq hS hf)

end FrontierPrime.Expanded
