import RoyalCourtContinuum.Spine.Court
import RoyalCourtContinuum.Spine.Fixed

/-! Mutual comparison is exactly equality up to coordinate permutation.
A separating set makes the partial bijection disjoint from its image. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
universe u
variable {α : Type u}

private theorem extend_pairs (A : α → Prop) (f g : α → α)
    (hinv : ∀ i, A i → g (f i) = i) (hsep : ∀ i, A i → ¬ A (f i)) :
    ∃ e : α ≃ α, ∀ i, A i → e i = f i := by
  classical
  let B (i : α) := A (g i) ∧ f (g i) = i
  let s (i : α) := if A i then f i else if B i then g i else i
  have ha (i : α) (h : A i) : s i = f i := if_pos h
  have hb (i : α) (h : B i) : s i = g i := by
    have hn : ¬ A i := by
      intro hi
      apply hsep (g i) h.1
      rwa [h.2]
    simp only [s,if_neg hn,if_pos h]
  have hs : ∀ i, s (s i) = i := by
    intro i
    by_cases h : A i
    · have e := hinv i h
      have k : B (f i) := by
        unfold B
        rw [e]
        exact ⟨h,rfl⟩
      rw [ha i h,hb _ k,e]
    · by_cases k : B i
      · rw [hb _ k,ha _ k.1,k.2]
      · have he : s i = i := by simp only [s,if_neg h,if_neg k]
        exact (congrArg s he).trans he
  exact ⟨⟨s,s,hs,hs⟩,ha⟩

theorem orbit_iff_permutation (U V : Ultrafilter α) :
    cls U = cls V ↔ ∃ e : α ≃ α, U.map e = V := by
  classical
  constructor
  · intro h
    by_cases he : U = V
    · subst V
      exact ⟨Equiv.refl _, Ultrafilter.map_id U⟩
    have sep : ∃ S : Set α, S ∈ U ∧ S ∉ V := by
      by_contra hn
      apply he
      symm
      apply Ultrafilter.eq_of_le
      apply Filter.le_def.mpr
      intro S hS
      exact Classical.byContradiction (fun hV => hn ⟨S,hS,hV⟩)
    obtain ⟨S,hS,hT⟩ := sep
    obtain ⟨g,hg⟩ := cls_le.mp h.le
    obtain ⟨f,hf⟩ := cls_le.mp h.ge
    have hgf : U.map (g ∘ f) = U := by rw [← Ultrafilter.map_map, hf, hg]
    have hn : f ⁻¹' (Sᶜ) ∈ U := by
      rw [← Ultrafilter.mem_map, hf]
      exact Ultrafilter.compl_mem_iff_notMem.mpr hT
    let A (i : α) := i ∈ S ∧ f i ∉ S ∧ g (f i) = i
    have ha : {i | A i} ∈ U := large_inter hS (large_inter hn (fixed_ae hgf))
    obtain ⟨e,he'⟩ := extend_pairs A f g (fun _ hi => hi.2.2) (fun _ hi hj => hi.2.1 hj.1)
    have heq : Filter.EventuallyEq (U : Filter α) (⇑e) f := by
      change {i | e i = f i} ∈ (U : Filter α)
      exact Filter.mem_of_superset (show {i | A i} ∈ (U : Filter α) from ha)
        (fun i hi => he' i hi)
    refine ⟨e, Eq.trans ?_ hf⟩
    apply Ultrafilter.coe_injective
    exact Filter.map_congr heq
  · rintro ⟨e, rfl⟩
    apply le_antisymm
    · apply cls_le.mpr
      refine ⟨e.symm,?_⟩
      have hi : e.symm ∘ e = id := funext (fun x => e.symm_apply_apply x)
      rw [Ultrafilter.map_map,hi,Ultrafilter.map_id]
    · exact cls_le.mpr ⟨e,rfl⟩

/-- The order quotient is the symmetry quotient of normalized colorings. -/
theorem ROYAL_COURT_PERMUTATION_IFF (c d : Color α) :
    colorClass c = colorClass d ↔ ∃ e : α ≃ α, ColorPull c e d := by
  rw [← cls_point c, ← cls_point d, orbit_iff_permutation]
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    intro A
    change A ∈ d.point ↔ A ∈ c.point.map e
    rw [he]
  · rintro ⟨e,he⟩
    exact ⟨e,Ultrafilter.ext fun A => (he A).symm⟩

end
end RoyalCourtContinuum
