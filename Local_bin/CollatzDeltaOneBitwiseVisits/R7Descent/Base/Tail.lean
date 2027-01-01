-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Base.Entry
public import R7Descent.Base.PassageEscape

/-!
# A lower tail for the orbit minimum

Above a level L a divergent trajectory has a future minimum b in (L,2L].
All trajectories entering [1,b] at b have the same minimum. Each such b
occurs in every sufficiently large band, with a common lower bound.
-/

@[expose] public section

namespace CollatzLocal.Gate

open Finset Passage

def band (N : ℕ) := {n ∈ range N | N < 3 * n ∧ Odd n}

theorem mem_band {n N : ℕ} :
    n ∈ band N ↔ N < 3 * n ∧ n < N ∧ Odd n := by
  simp only [band, mem_filter, mem_range]
  tauto

/-- Minimum on the entire odd orbit, including attainment. -/
def Minimum (b n : ℕ) : Prop :=
  (∃ i : ℕ, collatzAccel^[i] n = b) ∧ (∀ i : ℕ, b ≤ collatzAccel^[i] n)

variable {n b c x L N : ℕ}

theorem Minimum.unique (h : Minimum b n) (h' : Minimum c n) : b = c := by
  obtain ⟨i, hi⟩ := h.1
  obtain ⟨j, hj⟩ := h'.1
  exact le_antisymm ((h.2 j).trans_eq hj) ((h'.2 i).trans_eq hi)

theorem minimum_of_entry (hb : Bottom b) (h : Enters b b n) : Minimum b n := by
  obtain ⟨i, hi, hg, _⟩ := h.1
  refine ⟨⟨i, hi⟩, fun j => ?_⟩
  rcases lt_or_ge j i with hlt | hge
  · exact (hg j hlt).le
  rw [← Nat.sub_add_cancel hge, Function.iterate_add_apply, hi]
  exact hb.2.2 _

private theorem unscale {d y z : ℕ} (h : (n : ℝ) ≤ 2 ^ d * y * (z : ℝ)) :
    n ≤ 2 ^ d * y * z := by exact_mod_cast h

def Floor (onset loss : ℕ) : Prop :=
  ∀ {b N : ℕ}, Bottom b → onset * b ≤ N →
    ∃ A : Finset ℕ, A ⊆ band N ∧ (∀ n ∈ A, Minimum b n) ∧ N ≤ loss * b * A.card

theorem atom : Floor (2 ^ (4269617743 : ℕ)) (2 ^ (3746232315 : ℕ)) := by
  intro b N hb hN
  obtain ⟨A, ha, hm⟩ := first_entry hb.1 hb.2.1 le_rfl hN
  refine ⟨A, ?_, ?_, unscale hm⟩
  · intro n hn
    obtain ⟨hl, hh, ho, _⟩ := ha n hn
    exact mem_band.mpr ⟨hl, hh, ho⟩
  · exact fun n hn => minimum_of_entry hb (ha n hn).2.2.2

/-- One and the same minimum b for every subsequent sufficiently large N. -/
theorem Floor.escape_tail {onset loss : ℕ} (h : Floor onset loss) (hx : Odd x)
    (hd : ∀ i j : ℕ, collatzAccel^[i] x = collatzAccel^[j] x → i = j) (hxL : x ≤ L) :
    ∃ b, L < b ∧ b ≤ 2 * L ∧ Bottom b ∧ ∀ N, onset * (2 * L) ≤ N →
      ∃ A : Finset ℕ, A ⊆ band N ∧ (∀ n ∈ A, Minimum b n) ∧
        N ≤ loss * (2 * L) * A.card := by
  obtain ⟨b, hl, hu, hb⟩ := after_escape hx hd hxL
  refine ⟨b, hl, hu, hb, fun N hN => ?_⟩
  obtain ⟨A, ha, hm, hc⟩ := h hb ((Nat.mul_le_mul_left onset hu).trans hN)
  exact ⟨A, ha, hm, hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))⟩

/-- All but the listed exceptions have a visit at or below the tested height. -/
def Tested (onset loss L N : ℕ) : Prop :=
  onset * (2 * L) ≤ N ∧ ∃ E : Finset ℕ,
    loss * (2 * L) * E.card < N ∧
    ∀ n ∈ band N, n ∉ E → ∃ i : ℕ, collatzAccel^[i] n ≤ L

theorem Floor.repeats {onset loss : ℕ} (hp : Floor onset loss) (h : Tested onset loss L N)
    (hx : Odd x) (hxL : x ≤ L) :
    ∃ i j : ℕ, i < j ∧ collatzAccel^[i] x = collatzAccel^[j] x := by
  by_contra! hf
  have hd (i j : ℕ) (hij : collatzAccel^[i] x = collatzAccel^[j] x) : i = j :=
    le_antisymm (not_lt.mp (fun h => hf j i h hij.symm)) (not_lt.mp (fun h => hf i j h hij))
  obtain ⟨b, hl, _, _, hs⟩ := hp.escape_tail hx hd hxL
  obtain ⟨hN, E, hc, he⟩ := h
  obtain ⟨A, ha, hm, hlower⟩ := hs N hN
  have hsub : A ⊆ E := by
    intro n hn
    by_contra ho
    obtain ⟨i, hi⟩ := he n (ha hn) ho
    exact hl.not_ge (((hm n hn).2 i).trans hi)
  exact hc.not_ge (hlower.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))

theorem Floor.all_repeat_of_tests {onset loss : ℕ} (hp : Floor onset loss)
    (h : ∀ K : ℕ, ∃ L N, K ≤ L ∧ Tested onset loss L N) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ collatz^[i] x = collatz^[j] x := by
  apply ordinary_repeat_of_accel
  intro x hx
  obtain ⟨_, _, hL, ht⟩ := h x
  exact hp.repeats ht hx hL

end CollatzLocal.Gate
end
