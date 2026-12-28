import Mathlib

/-! A finite window separates any finite collection of subsets. A finite
lookup table on their traces records arbitrary prescribed values in α. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
open scoped Cardinal

universe u

private theorem coordinate_card (α : Type u) [Infinite α] :
    #(Finset α × Finset (Finset α × α)) = #α := by
  have hm : #α * #α = #α := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)
  have hp : #(Finset α × α) = #α := by
    rw [← Cardinal.mul_def, Cardinal.mk_finset_of_infinite α, hm]
  rw [← Cardinal.mul_def, Cardinal.mk_finset_of_infinite α,
    Cardinal.mk_finset_of_infinite (Finset α × α), hp, hm]

/-- Every finite list of distinct coordinates can take arbitrary values
simultaneously. This works at singular cardinals as well. -/
theorem independent_coordinates (α : Type u) [Infinite α] :
    ∃ f : Set α → α → α, ∀ (s : Finset (Set α)) (v : Set α → α),
      ∃ x : α, ∀ A ∈ s, f A x = v A := by
  classical
  obtain ⟨z⟩ := Infinite.nonempty α
  obtain ⟨e⟩ := Cardinal.eq.mp (coordinate_card α)
  let key (w : Finset α) (A : Set α) := w.filter (fun a => a ∈ A)
  let readAt (A : Set α) (r : Finset α × Finset (Finset α × α)) :=
    if h : ∃ y : α, (key r.1 A, y) ∈ r.2 then Classical.choose h else z
  refine ⟨fun A x => readAt A (e.symm x), ?_⟩
  intro s v
  have hex (A B : Set α) : ∃ a : α, (a ∈ A ↔ a ∈ B) → A = B := by
    by_cases h : A = B
    · exact ⟨z, fun _ => h⟩
    by_contra hn
    apply h
    apply Set.ext
    intro a
    by_contra ha
    exact hn ⟨a, fun he => (ha he).elim⟩
  let d (A B : Set α) := Classical.choose (hex A B)
  let w := (s ×ˢ s).image (fun p => d p.1 p.2)
  have sep (A : Set α) (hA : A ∈ s) (B : Set α) (hB : B ∈ s)
      (he : key w A = key w B) : A = B := by
    have hd : d A B ∈ w :=
      Finset.mem_image.mpr ⟨(A, B), Finset.mk_mem_product hA hB, rfl⟩
    have hk : d A B ∈ key w A ↔ d A B ∈ key w B := by rw [he]
    apply Classical.choose_spec (hex A B)
    change d A B ∈ A ↔ d A B ∈ B
    simpa only [key, Finset.mem_filter, hd, true_and] using hk
  let t := s.image (fun B => (key w B, v B))
  refine ⟨e (w, t), ?_⟩
  intro A hA
  change readAt A (e.symm (e (w, t))) = v A
  rw [e.symm_apply_apply]
  have hit : ∃ y : α, (key w A, y) ∈ t :=
    ⟨v A, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩
  have correct (y : α) (hy : (key w A, y) ∈ t) : y = v A := by
    obtain ⟨B, hB, he⟩ := Finset.mem_image.mp hy
    have hk : key w B = key w A := congrArg Prod.fst he
    have hv : v B = y := congrArg Prod.snd he
    exact hv.symm.trans (congrArg v (sep B hB A hA hk))
  change (if h : ∃ y : α, (key w A, y) ∈ t then Classical.choose h else z) = v A
  rw [dif_pos hit]
  exact correct _ (Classical.choose_spec hit)

end
end RoyalCourtContinuum
