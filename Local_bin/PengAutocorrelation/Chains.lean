import Mathlib

/-!
# Counting prescribed differences in a rectangle

Number both lists starting at zero.  The cells in chain `j` run along row
`j` to column `n - 1 - j`, then down that column.  The sum of the two
indices increases by one at every step.  The integer difference of the
list entries also increases strictly, but may skip some values.
-/

namespace Peng

open Finset

/-- Both dimensions allow zero. Only the indicated prefixes of A and B matter. -/
def differencePairs (m n : ℕ) (A B : ℕ → ℤ) (S : Finset ℤ) : Finset (ℕ × ℕ) :=
  ((range m) ×ˢ (range n)).filter fun p => A p.1 - B p.2 ∈ S

/-- Number of the chain containing a given pair of indices. -/
def chainIndex (n : ℕ) (p : ℕ × ℕ) : ℕ := min p.1 (n - 1 - p.2)

/-- The number of positions in chain j. -/
def chainLength (m n j : ℕ) : ℕ := m + n - 1 - 2 * j

def differenceChain (m n : ℕ) (A B : ℕ → ℤ) (S : Finset ℤ) (j : ℕ) :=
  (differencePairs m n A B S).filter fun p => chainIndex n p = j

@[simp] theorem mem_differencePairs {m n : ℕ} {A B : ℕ → ℤ} {S : Finset ℤ}
    {p : ℕ × ℕ} :
    p ∈ differencePairs m n A B S ↔
      (p.1 < m ∧ p.2 < n) ∧ A p.1 - B p.2 ∈ S := by
  simp only [differencePairs, mem_filter, mem_product, mem_range]

@[simp] theorem mem_differenceChain {m n j : ℕ} {A B : ℕ → ℤ} {S : Finset ℤ}
    {p : ℕ × ℕ} :
    p ∈ differenceChain m n A B S j ↔
      ((p.1 < m ∧ p.2 < n) ∧ A p.1 - B p.2 ∈ S) ∧ min p.1 (n - 1 - p.2) = j := by
  rw [differenceChain, Finset.mem_filter, mem_differencePairs]
  rfl

theorem differencePairs_card_eq_sum (m n : ℕ) (A B : ℕ → ℤ) (S : Finset ℤ) :
    (differencePairs m n A B S).card =
      ∑ j ∈ range (min m n), (differenceChain m n A B S j).card := by
  refine card_eq_sum_card_fiberwise (f := chainIndex n) ?_
  intro p hp
  obtain ⟨⟨h₁, h₂⟩, _⟩ := mem_differencePairs.mp hp
  rw [mem_coe, mem_range, chainIndex]
  omega

/-- The diagonal number, shifted to start at zero, is injective within a chain. -/
theorem differenceChain_card_le_length (m n j : ℕ) (A B : ℕ → ℤ) (S : Finset ℤ) :
    (differenceChain m n A B S j).card ≤ chainLength m n j := by
  refine (card_le_card_of_injOn (s := differenceChain m n A B S j)
    (t := range (chainLength m n j)) (fun p => p.1 + p.2 - j) ?_ ?_).trans
      (card_range _).le
  · intro p hp
    obtain ⟨⟨⟨h₁, h₂⟩, _⟩, h⟩ := mem_differenceChain.mp hp
    rw [mem_coe, mem_range, chainLength]
    change p.1 + p.2 - j < m + n - 1 - 2 * j
    omega
  · intro p hp q hq he
    obtain ⟨⟨⟨_, hp₂⟩, _⟩, h⟩ := mem_differenceChain.mp hp
    obtain ⟨⟨⟨_, hq₂⟩, _⟩, h'⟩ := mem_differenceChain.mp hq
    change p.1 + p.2 - j = q.1 + q.2 - j at he
    apply Prod.ext <;> omega

/-- No prescribed difference occurs twice on one chain. -/
theorem differenceChain_card_le_shifts {m n : ℕ} {A B : ℕ → ℤ}
    (hA : StrictMonoOn A (Set.Iio m)) (hB : StrictAntiOn B (Set.Iio n))
    (S : Finset ℤ) (j : ℕ) :
    (differenceChain m n A B S j).card ≤ S.card := by
  refine card_le_card_of_injOn (fun p => A p.1 - B p.2) ?_ ?_
  · intro p hp
    exact (mem_differenceChain.mp hp).1.2
  · intro p hp q hq he
    obtain ⟨⟨⟨hp₁, hp₂⟩, _⟩, h⟩ := mem_differenceChain.mp hp
    obtain ⟨⟨⟨hq₁, hq₂⟩, _⟩, h'⟩ := mem_differenceChain.mp hq
    change A p.1 - B p.2 = A q.1 - B q.2 at he
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · have ha := hA hp₁ hq₁ hlt
      have hb := hB.antitoneOn hp₂ hq₂ (by omega)
      omega
    · rw [heq] at he
      exact Prod.ext heq (hB.injOn hp₂ hq₂ (by omega))
    · have ha := hA hq₁ hp₁ hgt
      have hb := hB.antitoneOn hq₂ hp₂ (by omega)
      omega

/-- The general difference bound holds for every finite set of shifts. -/
theorem differencePairs_card_le {m n : ℕ} {A B : ℕ → ℤ}
    (hA : StrictMonoOn A (Set.Iio m)) (hB : StrictAntiOn B (Set.Iio n))
    (S : Finset ℤ) :
    (differencePairs m n A B S).card ≤
      ∑ j ∈ range (min m n), min (m + n - 1 - 2 * j) S.card := by
  rw [differencePairs_card_eq_sum]
  exact sum_le_sum fun j _ => le_min (differenceChain_card_le_length m n j A B S)
    (differenceChain_card_le_shifts hA hB S j)

/-- In particular, take zero and both signs of k distinct positive shifts. -/
theorem differencePairs_card_le_odd {m n k : ℕ} {A B : ℕ → ℤ} {S : Finset ℤ}
    (hA : StrictMonoOn A (Set.Iio m)) (hB : StrictAntiOn B (Set.Iio n))
    (hS : S.card = 2 * k + 1) :
    (differencePairs m n A B S).card ≤
      ∑ j ∈ range (min m n), min (m + n - 1 - 2 * j) (2 * k + 1) := by
  simpa only [hS] using differencePairs_card_le hA hB S

/-- Position `r` on chain `j`. The corner is at position `n - 1 - j`. -/
def chainCell (n j r : ℕ) : ℕ × ℕ :=
  (j + (r - (n - 1 - j)), min r (n - 1 - j))

theorem chainCell_sum (n j r : ℕ) :
    (chainCell n j r).1 + (chainCell n j r).2 = j + r := by
  simp only [chainCell]
  omega

theorem chainCell_spec {m n j r : ℕ} (hj : j < min m n)
    (hr : r < chainLength m n j) :
    ((chainCell n j r).1 < m ∧ (chainCell n j r).2 < n) ∧
      chainIndex n (chainCell n j r) = j := by
  simp only [chainCell, chainLength, chainIndex] at *
  omega

/-- The first m entries in the order 0,1,-1,2,-2,... listed increasingly. -/
def centeredAsc (m i : ℕ) : ℤ := (i : ℤ) - ↑((m - 1) / 2)

/-- The first n entries in the same order listed decreasingly. -/
def centeredDesc (n i : ℕ) : ℤ := (↑(n / 2) : ℤ) - i

theorem centeredAsc_strictMono (m : ℕ) : StrictMono (centeredAsc m) := by
  intro i j h
  simp only [centeredAsc]
  omega

theorem centeredDesc_strictAnti (n : ℕ) : StrictAnti (centeredDesc n) := by
  intro i j h
  simp only [centeredDesc]
  omega

theorem centered_interval_card (k : ℕ) :
    (Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
  rw [Int.card_Icc]
  omega

/-- The centered differences on chain j form consecutive integers.  Start at
the first one in [-k,k] and enumerate the next min(length, 2k+1) positions. -/
theorem centered_chain_lower_bound {m n j : ℕ} (hj : j < min m n) (k : ℕ) :
    min (m + n - 1 - 2 * j) (2 * k + 1) ≤
      (differenceChain m n (centeredAsc m) (centeredDesc n)
        (Icc (-(k : ℤ)) (k : ℤ)) j).card := by
  let offset := (m - 1) / 2 + n / 2 - j - k
  let L := min (m + n - 1 - 2 * j) (2 * k + 1)
  have hc : m + n - 3 ≤ 2 * ((m - 1) / 2 + n / 2) ∧
      2 * ((m - 1) / 2 + n / 2) ≤ m + n - 1 := by omega
  refine (card_range L).symm.le.trans (card_le_card_of_injOn
    (fun i => chainCell n j (offset + i)) ?_ ?_)
  · intro i hi
    have hi' : i < L := mem_range.mp hi
    dsimp [L] at hi'
    have hpos : offset + i < chainLength m n j := by
      dsimp [offset, chainLength]
      omega
    obtain ⟨hb, hcj⟩ := chainCell_spec hj hpos
    have hsum := chainCell_sum n j (offset + i)
    refine mem_differenceChain.mpr ⟨⟨hb, ?_⟩, hcj⟩
    rw [mem_Icc]
    dsimp [centeredAsc, centeredDesc]
    dsimp [offset] at hsum ⊢
    omega
  · intro i _ l _ h
    change chainCell n j (offset + i) = chainCell n j (offset + l) at h
    have hsum := chainCell_sum n j (offset + i)
    rw [h, chainCell_sum] at hsum
    omega

/-- Each individual chain of the centered pair attains the upper bound. -/
theorem centered_differenceChain_card {m n j : ℕ} (hj : j < min m n) (k : ℕ) :
    (differenceChain m n (centeredAsc m) (centeredDesc n)
      (Icc (-(k : ℤ)) (k : ℤ)) j).card =
      min (m + n - 1 - 2 * j) (2 * k + 1) := by
  refine le_antisymm (le_min (differenceChain_card_le_length _ _ _ _ _ _) ?_)
    (centered_chain_lower_bound hj k)
  rw [← centered_interval_card k]
  exact differenceChain_card_le_shifts
    ((centeredAsc_strictMono m).strictMonoOn _)
    ((centeredDesc_strictAnti n).strictAntiOn _) _ _

/-- Centered intervals attain the estimate for all sizes simultaneously. -/
theorem centered_differencePairs_card (m n k : ℕ) :
    (differencePairs m n (centeredAsc m) (centeredDesc n)
      (Icc (-(k : ℤ)) (k : ℤ))).card =
      ∑ j ∈ range (min m n), min (m + n - 1 - 2 * j) (2 * k + 1) := by
  rw [differencePairs_card_eq_sum]
  exact sum_congr rfl fun _ hj => centered_differenceChain_card (mem_range.mp hj) k

/-- Discrete rearrangement for differences of two finite ordered lists. -/
theorem differencePairs_rearrangement {m n k : ℕ} {A B : ℕ → ℤ} {S : Finset ℤ}
    (hA : StrictMonoOn A (Set.Iio m)) (hB : StrictAntiOn B (Set.Iio n))
    (hS : S.card = 2 * k + 1) :
    (differencePairs m n A B S).card ≤
    (differencePairs m n (centeredAsc m) (centeredDesc n)
      (Icc (-(k : ℤ)) (k : ℤ))).card := by
  rw [centered_differencePairs_card]
  exact differencePairs_card_le_odd hA hB hS

end Peng
