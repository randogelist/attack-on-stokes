import RoyalCourtWOB.PrimeReal.Spine.Placement

/-! Return every candidate skipped by the marker search to the free set.
The bounds on the two sides of (56) now use exactly the same reserve. -/
namespace RoyalCourtWOB.PrimeReal

open scoped Classical
noncomputable section
set_option autoImplicit false

theorem BX32_full_layout (est : PrimeEstimates) :
    ∃ p : Layout, p.spaced ∧ Set.range p.free = {r | Root r ∧ r ∉ p.reserved} ∧
      blockBudget p.reserved := by
  obtain ⟨s⟩ := est.data
  obtain ⟨a,ha,_,hc⟩ := s.positions est
  obtain ⟨p,_,he,hm,hgap⟩ := a.layout
  have fillEq : Set.range p.filler = s.stock := by rw [he,ha]
  have sub : p.reserved ⊆ s.stock ∪ Set.range s.tag := by
    rintro r (⟨j,rfl⟩ | hf)
    · exact Or.inr (hc ▸ hm j)
    · exact Or.inl (fillEq ▸ hf)
  have bd : blockBudget p.reserved := by
    intro k
    refine le_trans (Finset.card_le_card ?_) (s.budget k)
    intro r hr
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hi,sub hg⟩
  let D := {r | Root r ∧ r ∉ p.reserved}
  have unb : ∀ n : ℕ, ∃ r ∈ D, n < r := by
    intro n
    obtain ⟨r,⟨hroot,h₁,h₂⟩,hn⟩ := s.unused_unbounded n
    exact ⟨r,⟨hroot,fun hr => (sub hr).elim h₁ h₂⟩,hn⟩
  obtain ⟨d,hd,hrange⟩ := enumerate_set unb
  have mem (i : ℕ) : d i ∈ D := by rw [← hrange]; exact ⟨i,rfl⟩
  let q : Layout := {
    filler := p.filler
    free := d
    marker := p.marker
    reserve := p.reserve
    free_mono := hd
    marker_mono := p.marker_mono
    free_root := by
      intro i
      refine ⟨(mem i).1,lt_of_not_ge ?_⟩
      intro hle
      apply (mem i).2
      apply Or.inr
      rw [fillEq]
      exact Or.inl ⟨(mem i).1,hle⟩
    marker_root := p.marker_root
    distinct := fun i j h => (mem i).2 (Or.inl ⟨j,h.symm⟩)
    free_away := fun i j h => (mem i).2 (Or.inr ⟨j,h.symm⟩)
    marker_away := p.marker_away
  }
  exact ⟨q,hgap,hrange,bd⟩

end
end RoyalCourtWOB.PrimeReal
