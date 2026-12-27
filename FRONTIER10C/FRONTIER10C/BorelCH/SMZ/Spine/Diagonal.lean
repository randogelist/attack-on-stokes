import FRONTIER10C.BorelCH.SMZ.Spine.Schedule
import FRONTIER10C.BorelCH.SMZ.Spine.Baire

namespace FRONTIER10C.BorelCH.SMZ

set_option autoImplicit false

/-- Each real sequence serves twice. As an index it specifies a dense open test.
As a list it specifies the countably many values to avoid at that index.
All tests hold on the resulting set up to countably many exceptions. -/
theorem diagonal_selection (h : CH) (U : (ℕ → ℝ) → Set ℝ)
    (ho : ∀ s, IsOpen (U s)) (hd : ∀ s, Dense (U s)) :
    ∃ S : Set ℝ, ¬ S.Countable ∧ ∀ s, (S \ U s).Countable := by
  classical
  obtain ⟨R, htotal, hsmall⟩ := schedule_of_ch h
  have meet (t : ℕ → ℝ) :
      ∃ y : ℝ, y ∉ Set.range t ∧ ∀ s, R s t → y ∈ U s :=
    meet_avoiding U ho hd (hsmall t) t
  choose x hout hin using meet
  refine ⟨Set.range x, ?_, ?_⟩
  · intro hc
    obtain ⟨t, ht⟩ := Set.countable_iff_exists_subset_range.mp hc
    exact hout t (ht ⟨t, rfl⟩)
  · intro s
    refine ((hsmall s).image x).mono ?_
    rintro y ⟨⟨t, rfl⟩, hmiss⟩
    have hts : R t s := (htotal t s).resolve_right (fun hst => hmiss (hin t s hst))
    exact ⟨t, hts, rfl⟩

end FRONTIER10C.BorelCH.SMZ
