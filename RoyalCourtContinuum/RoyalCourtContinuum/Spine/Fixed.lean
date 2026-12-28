import Mathlib

/-! A self-map preserving an ultrafilter fixes almost every point.
Two bits separate the endpoints of every moved edge in a finite window.
A fine ultrafilter on the windows removes any size restriction on α. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
open Filter

universe u

variable {α : Type u}

private def shade (f : α → α) (rank : α → ℕ) (x : α) : Prop :=
  if h : rank (f x) < rank x then ¬ shade f rank (f x) else False
termination_by rank x
decreasing_by exact h

private theorem le_of_same_shade (f : α → α) (rank : α → ℕ) (x : α)
    (hs : shade f rank x ↔ shade f rank (f x)) : rank x ≤ rank (f x) := by
  by_contra hn
  have hd : rank (f x) < rank x := lt_of_not_ge hn
  have he : shade f rank x ↔ ¬ shade f rank (f x) := by
    rw [shade]
    simp [hd]
  have hno : ¬ shade f rank x := fun h => (he.mp h) (hs.mp h)
  exact hno (he.mpr (fun h => hno (hs.mpr h)))

private def edgeRank (s : Finset α) (x : α) : ℕ := by
  classical
  exact if h : x ∈ s then (s.equivFin ⟨x,h⟩).val else 0

private theorem edgeRank_eq {s : Finset α} {x : α} (hx : x ∈ s) :
    edgeRank s x = (s.equivFin ⟨x,hx⟩).val := by
  classical
  simp only [edgeRank, dif_pos hx]

private theorem same_vertex {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (ha : edgeRank s x ≤ edgeRank s y)
    (hb : s.card - edgeRank s x ≤ s.card - edgeRank s y) : y = x := by
  rw [edgeRank_eq hx, edgeRank_eq hy] at ha hb
  have hylt := (s.equivFin ⟨y,hy⟩).isLt
  have he : (s.equivFin ⟨y,hy⟩).val = (s.equivFin ⟨x,hx⟩).val := by omega
  have hsub : (⟨y,hy⟩ : ↥s) = ⟨x,hx⟩ := s.equivFin.injective (Fin.ext he)
  exact congrArg Subtype.val hsub

private theorem same_ae (U : Ultrafilter α) (p q : α → Prop)
    (h : (∀ᶠ x in U, p x) ↔ ∀ᶠ x in U, q x) :
    ∀ᶠ x in U, p x ↔ q x := by
  have hpq : ∀ᶠ x in U, p x → q x := Ultrafilter.eventually_imp.mpr h.mp
  have hqp : ∀ᶠ x in U, q x → p x := Ultrafilter.eventually_imp.mpr h.mpr
  exact (hpq.and hqp).mono (fun _ hx => ⟨hx.1,hx.2⟩)

private theorem limit_same {U : Ultrafilter α} {f : α → α} (h : U.map f = U)
    (V : Ultrafilter (Finset α)) (c : Finset α → α → Prop) :
    ∀ᶠ x in U, ∀ᶠ s in V, c s x ↔ c s (f x) := by
  let p (x : α) := ∀ᶠ s in V, c s x
  have hp : (∀ᶠ x in U, p x) ↔ ∀ᶠ x in U, p (f x) := by
    change {x | p x} ∈ U ↔ {x | p x} ∈ U.map f
    rw [h]
  refine (same_ae U p (fun x => p (f x)) hp).mono ?_
  intro x hx
  exact same_ae V (fun s => c s x) (fun s => c s (f x)) hx

/-- Fixed-point rigidity on an arbitrary carrier. -/
theorem fixed_ae {U : Ultrafilter α} {f : α → α} (h : U.map f = U) :
    {x | f x = x} ∈ U := by
  classical
  let V := Ultrafilter.of (atTop : Filter (Finset α))
  have large (x : α) : ∀ᶠ s in (V : Filter (Finset α)), x ∈ s := by
    have hx : ∀ᶠ s in (atTop : Filter (Finset α)), x ∈ s :=
      (eventually_ge_atTop ({x} : Finset α)).mono
        (fun _ hs => Finset.singleton_subset_iff.mp hs)
    exact Ultrafilter.of_le (atTop : Filter (Finset α)) hx
  let rev (s : Finset α) (x : α) := s.card - edgeRank s x
  have ha := limit_same h V (fun s => shade f (edgeRank s))
  have hb := limit_same h V (fun s => shade f (rev s))
  change ∀ᶠ x in U, f x = x
  refine (ha.and hb).mono ?_
  intro x hx
  obtain ⟨s,⟨hs,ht⟩,h₁,h₂⟩ :=
    (((large x).and (large (f x))).and (hx.1.and hx.2)).exists
  exact same_vertex hs ht (le_of_same_shade f (edgeRank s) x h₁)
    (le_of_same_shade f (rev s) x h₂)

end
end RoyalCourtContinuum
