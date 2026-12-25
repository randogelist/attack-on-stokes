import BUGEAUD_DURAND.ShellMobius

/-! Exact finite character window at separated scale. The zero-mode
cardinality is derived without distribution or cancellation assumptions. -/
namespace BugeaudDurand.FourierWindow

open scoped BigOperators
open BugeaudDurand.ResidueCount

noncomputable section

def residueWindow (M b c : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range M).filter (fun r => r ≤ c*b ∨ M-r ≤ c*b)

/-- The actual two one-sided windows are disjoint intervals. -/
theorem BD_residueWindow_union (M b c : ℕ) (hs : 2*c*b < M) :
    residueWindow M b c =
      (Finset.range (c*b+1)) ∪ (Finset.Ico (M-c*b) M) := by
  classical
  have ht : 2*(c*b) < M := by simpa only [mul_assoc] using hs
  ext r
  simp only [residueWindow,Finset.mem_filter,Finset.mem_range,
    Finset.mem_union,Finset.mem_Ico]
  omega

theorem BD_residueWindow_disjoint (M b c : ℕ) (hs : 2*c*b < M) :
    Disjoint (Finset.range (c*b+1)) (Finset.Ico (M-c*b) M) := by
  have ht : 2*(c*b) < M := by simpa only [mul_assoc] using hs
  refine Finset.disjoint_left.mpr ?_
  intro r hr hr'
  have h1 := Finset.mem_range.mp hr
  have h2 := Finset.mem_Ico.mp hr'
  omega

/-- Exact unsmoothed DFT zero coefficient. -/
theorem BD_residueWindow_card (M b c : ℕ) (hs : 2*c*b < M) :
    (residueWindow M b c).card = 2*c*b+1 := by
  have ht : 2*(c*b) < M := by simpa only [mul_assoc] using hs
  rw [BD_residueWindow_union M b c hs,
    Finset.card_union_of_disjoint (BD_residueWindow_disjoint M b c hs)]
  simp only [Finset.card_range,Nat.card_Ico]
  rw [mul_assoc]
  omega

theorem BD_residueWindow_selector (M b c r : ℕ)
    (hM : 0 < M) (hr : r < M) (hs : 2*c*b < M) :
    (if r ∈ residueWindow M b c then (1:ℤ) else 0) =
      (if r ≤ c*b then 1 else 0) + (if M-r ≤ c*b then 1 else 0) := by
  classical
  have ht : 2*(c*b) < M := by simpa only [mul_assoc] using hs
  have hmem : r ∈ residueWindow M b c ↔ r ≤ c*b ∨ M-r ≤ c*b := by
    simp [residueWindow,hr]
  by_cases h1 : r ≤ c*b
  · have h2 : ¬ M-r ≤ c*b := by omega
    simp [hmem,h1,h2]
  · by_cases h2 : M-r ≤ c*b <;> simp [hmem,h1,h2]

/-- Character-window polynomial, generic in the coefficient ring.
At a root of unity it is the literal Fourier window coefficient. -/
def windowCharacter {R : Type*} [CommSemiring R] (z : R) (M b c : ℕ) : R :=
  ∑ r ∈ residueWindow M b c, z^r

theorem BD_windowCharacter_zero {R : Type*} [CommSemiring R]
    (M b c : ℕ) (hs : 2*c*b < M) :
    windowCharacter (1:R) M b c = ((2*c*b+1:ℕ):R) := by
  unfold windowCharacter
  simp [BD_residueWindow_card M b c hs]

theorem BD_windowCharacter_split {R : Type*} [CommSemiring R]
    (z : R) (M b c : ℕ) (hs : 2*c*b < M) :
    windowCharacter z M b c =
      (∑ r ∈ Finset.range (c*b+1), z^r) +
      (∑ r ∈ Finset.Ico (M-c*b) M, z^r) := by
  classical
  unfold windowCharacter
  rw [BD_residueWindow_union M b c hs,
    Finset.sum_union (BD_residueWindow_disjoint M b c hs)]

#print axioms BD_residueWindow_card
#print axioms BD_residueWindow_selector
#print axioms BD_windowCharacter_zero
#print axioms BD_windowCharacter_split

end
end BugeaudDurand.FourierWindow
