import CollatzDeltaOne.Monks.Spine.Statement

namespace CollatzDeltaOne.Monks

set_option autoImplicit false

theorem mem_starts {S : Finset ℕ} {J h i : ℕ} :
    i ∈ starts S J h ↔ i ∈ S ∧ ∃ q : ℕ, 0 < q ∧ q ≤ J ∧ i + q * h ∈ S := by
  rw [starts, Finset.mem_filter, Finset.card_pos]
  constructor
  · rintro ⟨hi, r, hr⟩
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hr
    exact ⟨hi, r+1, Nat.succ_pos _, Finset.mem_range.mp hr, he⟩
  · rintro ⟨hi, q, hq, hJ, he⟩
    refine ⟨hi, q-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rwa [Nat.sub_add_cancel hq]

private theorem no_collision {S : Finset ℕ} {J h i j a b : ℕ}
    (hi : i ∈ S \ starts S J h) (hj : j ∈ S)
    (ha : a < J) (hlt : b < a) (he : i + a*h = j + b*h) : False := by
  obtain ⟨his, hnot⟩ := Finset.mem_sdiff.mp hi
  have hsum : i + (a-b)*h + b*h = j + b*h := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hlt.le]
    exact he
  have heq : i + (a-b)*h = j := Nat.add_right_cancel hsum
  have hm : i + (a-b)*h ∈ S := by rw [heq]; exact hj
  exact hnot (mem_starts.mpr ⟨his, a-b, by omega, by omega, hm⟩)

/-- The J translates of the indices with no forward partner are disjoint.
Each lies below 2N. No approximation or distributional input is used. -/
theorem packing {S : Finset ℕ} {J N h : ℕ} (hS : ∀ i ∈ S, i < N)
    (hsmall : J*h ≤ N) :
    J * (S \ starts S J h).card ≤ 2*N := by
  let A := S \ starts S J h
  have hcard : ((Finset.range J).product A).card ≤ (Finset.range (2*N)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 + p.1*h)
    · rintro ⟨a,i⟩ hp
      obtain ⟨ha, hi⟩ := Finset.mem_product.mp hp
      have ha' : a < J := Finset.mem_range.mp ha
      change i ∈ S \ starts S J h at hi
      have hi' : i < N := hS i (Finset.mem_sdiff.mp hi).1
      have hab := (Nat.mul_le_mul_right h ha'.le).trans hsmall
      exact Finset.mem_range.mpr (show i + a*h < 2*N by omega)
    · rintro ⟨a,i⟩ hp ⟨b,j⟩ hq he
      change i + a*h = j + b*h at he
      obtain ⟨ha, hi⟩ := Finset.mem_product.mp hp
      obtain ⟨hb, hj⟩ := Finset.mem_product.mp hq
      have ha' : a < J := Finset.mem_range.mp ha
      have hb' : b < J := Finset.mem_range.mp hb
      change i ∈ S \ starts S J h at hi
      change j ∈ S \ starts S J h at hj
      rcases lt_trichotomy a b with hab | hab | hab
      · exact (no_collision hj (Finset.mem_sdiff.mp hi).1 hb' hab he.symm).elim
      · subst b
        have hij : i = j := Nat.add_right_cancel he
        subst j
        rfl
      · exact (no_collision hi (Finset.mem_sdiff.mp hj).1 ha' hab he).elim
  simpa only [A, Finset.card_product, Finset.card_range] using hcard

theorem many_starts {S : Finset ℕ} {J N h : ℕ} (hS : ∀ i ∈ S, i < N)
    (hdense : 4*N ≤ J*S.card) (hsmall : J*h ≤ N) :
    N ≤ J * (starts S J h).card := by
  have hpack := packing hS hsmall
  have hsub : starts S J h ⊆ S := Finset.filter_subset _ _
  have hsum : J * (S \ starts S J h).card + J * (starts S J h).card =
      J * S.card := by
    rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
  omega

end CollatzDeltaOne.Monks
