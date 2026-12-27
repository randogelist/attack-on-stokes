import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.Spine.Statements

namespace FRONTIER10C.BorelCH.SMZ.AdditiveBasis

set_option autoImplicit false

/-- A reflection about r/2 lets both summands meet every active open test.
Avoiding the list t also gives an uncountability witness for the first range. -/
theorem meet_pair_avoiding {ι : Type} (U : ι → Set ℝ)
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i))
    {A : Set ι} (ha : A.Countable) (t : ℕ → ℝ) (r : ℝ) :
    ∃ x : ℝ, x ∉ Set.range t ∧ ∀ i ∈ A, x ∈ U i ∧ r - x ∈ U i := by
  let f : ℝ → ℝ := fun x => r - x
  have hc : Continuous f := continuous_sub_left r
  have hop : IsOpenMap f := isOpenMap_sub_left r
  let V : ι → Set ℝ := fun i => U i ∩ f ⁻¹' (U i)
  have hVo (i : ι) : IsOpen (V i) := (ho i).inter ((ho i).preimage hc)
  have hVd (i : ι) : Dense (V i) :=
    (hd i).inter_of_isOpen_left ((hd i).preimage hop) (ho i)
  exact meet_avoiding V hVo hVd ha t

end FRONTIER10C.BorelCH.SMZ.AdditiveBasis
