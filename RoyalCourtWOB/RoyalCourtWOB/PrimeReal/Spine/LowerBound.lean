import RoyalCourtWOB.PrimeReal.Spine.RootSeries
import RoyalCourtWOB.PrimeReal.Spine.BX34

/-!
BX34 for the harmonic prime weights. Enumerate the actual reserved
indices through the cutoff and apply the uniform remainder bound to
every subset of the reserve.
-/
namespace RoyalCourtWOB.PrimeReal

open scoped Classical
noncomputable section
set_option autoImplicit false

def reserveThrough (G : Set ℕ) (X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter (fun r => r ∈ G)

private theorem enumPrefix (s : Finset ℕ) (e : Fin s.card ≃ ↥s) (E : Set ℕ) :
    reservePrefix (fun i => (weight (e i).val : ℝ))
      (fun i => decide ((e i).val ∈ E)) = ∑ r ∈ s, term E r := by
  unfold reservePrefix
  refine Finset.sum_bij (fun i _ => (e i).val) ?_ ?_ ?_ ?_
  · intro i _
    exact (e i).property
  · intro i _ j _ he
    exact e.injective (Subtype.ext he)
  · intro r hr
    refine ⟨e.symm ⟨r,hr⟩, Finset.mem_univ _, ?_⟩
    rw [e.apply_symm_apply]
  · intro i _
    by_cases h : (e i).val ∈ E <;> simp [term,h]

theorem sum_reserveThrough {E G : Set ℕ} (hE : E ⊆ G) (X : ℕ) :
    ∑ r ∈ reserveThrough G X, term E r = ∑ r ∈ Finset.range (X+1), term E r := by
  unfold reserveThrough
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro r hr hnot
  have hn : r ∉ E := fun h => hnot (Finset.mem_filter.mpr ⟨hr, hE h⟩)
  exact if_neg hn

/-- No disjointness or prime hypothesis is needed for the estimate
once both sum representations hold. -/
theorem BX34_mass (D G : Set ℕ) (x : ℝ) {X : ℕ} (hX : 0 < X)
    (complete : ∀ A ⊆ D, ∃ E ⊆ G, mass A + mass E = x)
    (total : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ A ⊆ D, ∃ E ⊆ G, mass A + mass E = y) :
    1 ≤ 2 * (tailCap X : ℝ) * 3 ^ (reserveThrough G X).card := by
  let s := reserveThrough G X
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine BX34 (A := {A : Set ℕ // A ⊆ D}) (B := {E : Set ℕ // E ⊆ G})
    (g := s.card) (T := (tailCap X : ℝ)) (fun a => mass a.val) (fun b => mass b.val)
    x (fun i => (weight (e i).val : ℝ))
    (fun b i => decide ((e i).val ∈ b.val)) ?_ ?_ ?_
  · intro a
    obtain ⟨E,hE,he⟩ := complete a.val a.property
    exact ⟨⟨E,hE⟩, he⟩
  · intro y hy
    obtain ⟨A,hA,E,hE,he⟩ := total y hy
    exact ⟨⟨A,hA⟩, ⟨E,hE⟩, he⟩
  · intro b
    have he := (enumPrefix s e b.val).trans (sum_reserveThrough b.property X)
    rw [he]
    exact Set.mem_Icc.mpr (mass_remainder b.val hX)

/-- For a reserve of roots the exponent counts precisely the reserved
roots r with r ≤ X. -/
theorem BX34_roots (D G : Set ℕ) (x : ℝ) {X : ℕ} (hX : 0 < X)
    (roots : ∀ r ∈ G, Root r)
    (complete : ∀ A ⊆ D, ∃ E ⊆ G, mass A + mass E = x)
    (total : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ A ⊆ D, ∃ E ⊆ G, mass A + mass E = y) :
    1 ≤ 2 * (tailCap X : ℝ) *
      3 ^ ((Finset.range (X+1)).filter (fun r => r ∈ G ∧ Root r)).card := by
  have h : (Finset.range (X+1)).filter (fun r => r ∈ G ∧ Root r) =
      reserveThrough G X := by
    ext r
    simp only [reserveThrough, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,roots r h.2⟩⟩
  rw [h]
  exact BX34_mass D G x hX complete total

end
end RoyalCourtWOB.PrimeReal
