import FRONTIER10C.BorelCH.SMZ.Spine.Statements

namespace FRONTIER10C.BorelCH.SMZ

set_option autoImplicit false

/-- Meet the chosen dense open sets while avoiding every term of the list t. -/
theorem meet_avoiding {ι : Type} (U : ι → Set ℝ)
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i))
    {A : Set ι} (ha : A.Countable) (t : ℕ → ℝ) :
    ∃ x : ℝ, x ∉ Set.range t ∧ ∀ i ∈ A, x ∈ U i := by
  let _ : Countable ↥A := ha.to_subtype
  let V : (↥A ⊕ ℕ) → Set ℝ :=
    Sum.elim (fun i : ↥A => U i.val) (fun n : ℕ => ({t n} : Set ℝ)ᶜ)
  have hVo : ∀ j, IsOpen (V j) := by
    rintro (i | n)
    · exact ho i.val
    · change IsOpen ({t n} : Set ℝ)ᶜ
      exact isOpen_compl_singleton
  have hVd : ∀ j, Dense (V j) := by
    rintro (i | n)
    · exact hd i.val
    · exact dense_compl_singleton (t n)
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen (f := V) hVo hVd).nonempty
  refine ⟨x, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hne : x ≠ t n := Set.mem_iInter.mp hx (Sum.inr n)
    exact hne hn.symm
  · intro i hi
    exact Set.mem_iInter.mp hx (Sum.inl ⟨i, hi⟩)

end FRONTIER10C.BorelCH.SMZ
