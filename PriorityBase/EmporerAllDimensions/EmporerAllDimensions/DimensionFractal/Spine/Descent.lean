import EmporerAllDimensions.DimensionFractal.Spine.Copies

/-!
# Descent to the two open bars

A bounded sequence of allowed inverse steps gives a common ternary address.
Thus a point outside the jointly coded carpet cannot remain in the excess
through an infinite descent that avoids every finite copy of the bars.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

/-- A bounded set admitting an allowed tail in the same set at each point
is contained in the carpet. The tail need not be unique. -/
theorem subset_carpet_of_descent {S : Set (ℝ × ℝ)}
    (hbox : ∀ p ∈ S, (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1))
    (hstep : ∀ p ∈ S, ∃ (i : Fin 5) (q : ℝ × ℝ), q ∈ S ∧ p = tile i q) :
    S ⊆ carpet := by
  let T := {p : ℝ × ℝ // p ∈ S}
  have liftStep (p : T) : ∃ d : Fin 5 × T, p.val = tile d.1 d.2.val := by
    obtain ⟨i, q, hq, he⟩ := hstep p.val p.property
    exact ⟨(i, ⟨q, hq⟩), he⟩
  let advance : T → Fin 5 × T := fun p => Classical.choose (liftStep p)
  have advance_eq (p : T) : p.val = tile (advance p).1 (advance p).2.val :=
    Classical.choose_spec (liftStep p)
  intro p hp
  let path : ℕ → T := Nat.rec (motive := fun _ => T) ⟨p, hp⟩ (fun _ q => (advance q).2)
  let digit : ℕ → Fin 5 := fun k => (advance (path k)).1
  let X : ℕ → ℝ := fun k => (path k).val.1
  let Y : ℕ → ℝ := fun k => (path k).val.2
  have he (k : ℕ) : (path k).val = tile (digit k) (path (k+1)).val :=
    advance_eq (path k)
  refine ⟨fun k => dx (digit k), fun k => dy (digit k), X, Y, rfl, rfl, ?_, ?_,
    fun k => digit_allowed (digit k)⟩
  · intro k
    have hu := (hbox (path k).val (path k).property).1
    exact ⟨hu.1, hu.2, ((tile_eq _ _ _).mp (he k)).1⟩
  · intro k
    have hv := (hbox (path k).val (path k).property).2
    exact ⟨hv.1, hv.2, ((tile_eq _ _ _).mp (he k)).2⟩

/-- Every excess point has a finite address ending on an open bar. -/
theorem excess_address {p : ℝ × ℝ} (h : p ∈ excess) :
    ∃ (w : List (Fin 5)) (q : ℝ × ℝ), q ∈ openBars ∧ place w q = p := by
  let S : Set (ℝ × ℝ) := {u | u ∈ excess ∧
    ¬ ∃ (w : List (Fin 5)) (v : ℝ × ℝ), v ∈ openBars ∧ place w v = u}
  have hs : S ⊆ carpet := by
    apply subset_carpet_of_descent
    · rintro ⟨x, y⟩ hu
      have hp : (x,y) ∈ shape P := hu.1.1.1
      exact shape_inside hp
    · intro u hu
      rcases excess_step hu.1 with hb | ⟨i, q, hq, he⟩
      · exact False.elim (hu.2 ⟨[], u, hb, by rw [place]⟩)
      · refine ⟨i, q, ⟨hq, ?_⟩, he⟩
        rintro ⟨w, v, hv, hw⟩
        apply hu.2
        refine ⟨i :: w, v, hv, ?_⟩
        rw [place, hw]
        exact he.symm
  by_contra hn
  exact h.2 (hs ⟨h, hn⟩)

/-- Exact geometric excess, indexed by all finite words including the empty word. -/
theorem excess_union : excess = ⋃ w : List (Fin 5), place w '' openBars := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨w, q, hq, he⟩ := excess_address hp
    exact Set.mem_iUnion.mpr ⟨w, q, hq, he⟩
  · intro p hp
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hp
    obtain ⟨q, hq, rfl⟩ := hw
    exact (copy_excess w hq).1

theorem excess_interior {p : ℝ × ℝ} (h : p ∈ excess) : interiorPoint p := by
  obtain ⟨w, q, hq, rfl⟩ := excess_address h
  exact (copy_excess w hq).2

end EmporerAllDimensions.DimensionFractal
