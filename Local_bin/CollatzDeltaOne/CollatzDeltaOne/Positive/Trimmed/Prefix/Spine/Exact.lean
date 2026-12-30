import CollatzDeltaOne.Spine.Witness

/-!
For each inclusive cutoff, take the least time by which every start
that ever reaches 1 has been witnessed. Restriction to a smaller
cutoff preserves exactness. This supplies no computable time bound.
-/

namespace CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
set_option autoImplicit false

theorem witnessed_mono (X : ℕ) {S T : ℕ} (h : S ≤ T) :
    witnessed X S ⊆ witnessed X T := by
  intro n hn
  obtain ⟨hx,k,hk,he⟩ := (mem_witnessed X S n).mp hn
  have ht : k < T+1 := (Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ h)
  exact (mem_witnessed X T n).mpr ⟨hx,k,Finset.mem_range.mpr ht,he⟩

theorem witnessed_sub (X T : ℕ) : witnessed X T ⊆ Inverse.hits X := by
  intro n hn
  obtain ⟨hx,k,_,he⟩ := (mem_witnessed X T n).mp hn
  obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hx
  exact (mem_hits X n).mpr ⟨hu,hp,k,he⟩

theorem restrict_exact {X Y T : ℕ} (h : Y ≤ X)
    (ht : witnessed X T = Inverse.hits X) : witnessed Y T = Inverse.hits Y := by
  ext n
  constructor
  · intro hn
    exact witnessed_sub Y T hn
  · intro hn
    obtain ⟨hu,hh⟩ := (mem_hits Y n).mp hn
    have hx : n ∈ Inverse.hits X := (mem_hits X n).mpr ⟨hu.trans h,hh⟩
    rw [← ht] at hx
    have hw := ((mem_witnessed X T n).mp hx).2
    exact (mem_witnessed Y T n).mpr ⟨Finset.mem_Icc.mpr ⟨hh.1,hu⟩,hw⟩

theorem exact_time :
    ∃ τ : ℕ → ℕ, Monotone τ ∧ ∀ X T : ℕ,
      τ X ≤ T ↔ witnessed X T = Inverse.hits X := by
  classical
  let τ : ℕ → ℕ := fun X => Nat.find (witnessed_eq X)
  have he (X : ℕ) : witnessed X (τ X) = Inverse.hits X :=
    Nat.find_spec (witnessed_eq X)
  have hmin (X T : ℕ) (h : witnessed X T = Inverse.hits X) : τ X ≤ T :=
    Nat.find_min' (witnessed_eq X) h
  refine ⟨τ, ?_, ?_⟩
  · intro Y X h
    exact hmin Y (τ X) (restrict_exact h (he X))
  · intro X T
    refine ⟨?_, hmin X T⟩
    intro h
    ext n
    constructor
    · intro hn
      exact witnessed_sub X T hn
    · intro hn
      rw [← he X] at hn
      exact witnessed_mono X h hn

end CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
