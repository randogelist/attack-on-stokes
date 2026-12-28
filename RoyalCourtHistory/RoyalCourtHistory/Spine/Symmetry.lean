import RoyalCourtHistory.Spine.Compare

/-! A mutual reduction can be realized by a permutation.
On two disjoint supports the inverse maps extend by exchanging pairs. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

private theorem extend_pairs (A : ℕ → Prop) (f g : ℕ → ℕ)
    (hinv : ∀ i, A i → g (f i) = i) (hsep : ∀ i, A i → ¬ A (f i)) :
    ∃ e : ℕ ≃ ℕ, ∀ i, A i → e i = f i := by
  classical
  let B (i : ℕ) := A (g i) ∧ f (g i) = i
  let s (i : ℕ) := if A i then f i else if B i then g i else i
  have ha (i : ℕ) (h : A i) : s i = f i := if_pos h
  have hb (i : ℕ) (h : B i) : s i = g i := by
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

theorem orbit_iff_permutation (U V : Point) :
    cls U = cls V ↔ ∃ e : ℕ ≃ ℕ, Push U e V := by
  classical
  constructor
  · intro h
    by_cases he : U = V
    · subst V
      exact ⟨Equiv.refl _,fun _ => Iff.rfl⟩
    obtain ⟨S,hS,hT⟩ := Point.test_of_ne he
    obtain ⟨g,hg⟩ := (cls_eq.mp h).1
    obtain ⟨f,hf⟩ := (cls_eq.mp h).2
    let A (i : ℕ) := S i ∧ ¬ S (f i) ∧ g (f i) = i
    have hA : U.large A :=
      U.both hS (U.both ((hf _).mp ((V.neg S).mpr hT)) (fixed_ae (hf.trans hg)))
    obtain ⟨e,he'⟩ := extend_pairs A f g (fun _ hi => hi.2.2)
      (fun _ hi hj => hi.2.1 hj.1)
    exact ⟨e,hf.congr (U.mono hA (fun i hi => (he' i hi).symm))⟩
  · rintro ⟨e,he⟩
    apply cls_eq.mpr
    refine ⟨⟨e.symm,?_⟩,⟨e,he⟩⟩
    intro p
    have h := he (fun i => p (e.symm i))
    simpa only [Equiv.symm_apply_apply] using h.symm

theorem color_orbit_iff (c d : NormalizedColor) :
    cls c.point = cls d.point ↔ ∃ e : ℕ ≃ ℕ, ColorPull c e d :=
  orbit_iff_permutation c.point d.point

/-- An arbitrary admissible orientation is either the readout or its flip. -/
theorem color_up_to_flip (c : (ℕ → Prop) → Prop) (h : Admissible c) :
    ∃ U : Point, (∀ A, c A ↔ U.large A) ∨ (∀ A, c A ↔ ¬ U.large A) := by
  classical
  by_cases a : c (fun _ => False)
  · let d := fun A => ¬ c A
    have hd : Admissible d := by
      intro A B C hm
      have hc := h A B C hm
      exact ⟨hc.2,fun hn => hc.1 ⟨not_not.mp hn.1,not_not.mp hn.2.1,not_not.mp hn.2.2⟩⟩
    obtain ⟨U,hu,_⟩ := (ROYAL_COURT_ULTRAFILTER_CLASSIFICATION d).mp
      ⟨fun hn => hn a,hd⟩
    refine ⟨U,Or.inr ?_⟩
    intro A
    exact ⟨fun ha hU => (hu A).mpr hU ha,
      fun hn => Classical.byContradiction (fun hna => hn ((hu A).mp hna))⟩
  · obtain ⟨U,hu,_⟩ := (ROYAL_COURT_ULTRAFILTER_CLASSIFICATION c).mp ⟨a,h⟩
    exact ⟨U,Or.inl hu⟩

end
end RoyalCourtHistory
