import EmporerAllDimensions.DimensionFractal.Spine.Copies
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-!
# A finite grid with two additional strips

The five translated triangles are disjoint. The horizontal strip avoids
them all. The vertical strip contributes its first point a second time,
through the translated origin. This computation uses only finite sets.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

def shiftCell (N : ℕ) (i : Fin 5) (g : ℕ × ℕ) : ℕ × ℕ :=
  ((dx i).val * N + g.1, (dy i).val * N + g.2)

def nextGrid (N : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin 5)).biUnion fun i => S.image (shiftCell N i)) ∪
  ((Finset.range N).image fun t => (N + t, N)) ∪
  ((Finset.range N).image fun t => (2 * N, N + t))

private def shiftedGrid (N : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin 5)).biUnion fun i => S.image (shiftCell N i)

private def horizontalStrip (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N).image fun t => (N + t, N)

private def verticalStrip (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N).image fun t => (2 * N, N + t)

private theorem block_eq {N a b u v : ℕ} (hu : u < N) (hv : v < N)
    (he : a * N + u = b * N + v) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have hle := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hle
    omega
  · exact h
  · have hle := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hle
    omega

theorem shiftCell_injective (N : ℕ) (i : Fin 5) : Function.Injective (shiftCell N i) := by
  intro p q he
  have hx : (dx i).val * N + p.1 = (dx i).val * N + q.1 := congrArg Prod.fst he
  have hy : (dy i).val * N + p.2 = (dy i).val * N + q.2 := congrArg Prod.snd he
  exact Prod.ext (Nat.add_left_cancel hx) (Nat.add_left_cancel hy)

private theorem shifts_pairwise (N : ℕ) (S : Finset (ℕ × ℕ))
    (hs : ∀ g ∈ S, g.1 < N ∧ g.2 ≤ g.1) :
    ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
      (fun i => S.image (shiftCell N i)) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro g hgi hgj
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hgi
  obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hgj
  obtain ⟨px, py⟩ := hs p hp
  obtain ⟨qx, qy⟩ := hs q hq
  have hx : (dx i).val * N + p.1 = (dx j).val * N + q.1 := congrArg Prod.fst he.symm
  have hy : (dy i).val * N + p.2 = (dy j).val * N + q.2 := congrArg Prod.snd he.symm
  apply hij
  exact digit_unique (Fin.ext (block_eq px qx hx))
    (Fin.ext (block_eq (lt_of_le_of_lt py px) (lt_of_le_of_lt qy qx) hy))

private theorem shiftedGrid_card (N : ℕ) (S : Finset (ℕ × ℕ))
    (hs : ∀ g ∈ S, g.1 < N ∧ g.2 ≤ g.1) :
    (shiftedGrid N S).card = 5 * S.card := by
  unfold shiftedGrid
  rw [Finset.card_biUnion (shifts_pairwise N S hs)]
  have he : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
      (S.image (shiftCell N i)).card = S.card :=
    fun i _ => Finset.card_image_of_injective S (shiftCell_injective N i)
  rw [Finset.sum_const_nat (f := fun i : Fin 5 => (S.image (shiftCell N i)).card) he,
    Finset.card_fin]

private theorem horizontalStrip_card (N : ℕ) : (horizontalStrip N).card = N := by
  have hi : Function.Injective (fun t : ℕ => (N + t, N)) := by
    intro a b he
    exact Nat.add_left_cancel (show N + a = N + b from congrArg Prod.fst he)
  unfold horizontalStrip
  rw [Finset.card_image_of_injective _ hi, Finset.card_range]

private theorem verticalStrip_card (N : ℕ) : (verticalStrip N).card = N := by
  have hi : Function.Injective (fun t : ℕ => (2 * N, N + t)) := by
    intro a b he
    exact Nat.add_left_cancel (show N + a = N + b from congrArg Prod.snd he)
  unfold verticalStrip
  rw [Finset.card_image_of_injective _ hi, Finset.card_range]

private theorem horizontal_disjoint (N : ℕ) (S : Finset (ℕ × ℕ))
    (hs : ∀ g ∈ S, g.1 < N ∧ g.2 ≤ g.1) :
    Disjoint (shiftedGrid N S) (horizontalStrip N) := by
  unfold shiftedGrid horizontalStrip
  apply Finset.disjoint_left.mpr
  intro g hg hh
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hi
  obtain ⟨px, py⟩ := hs p hp
  have htN := Finset.mem_range.mp ht
  have hx : (dx i).val * N + p.1 = N + t := congrArg Prod.fst he
  have hy : (dy i).val * N + p.2 = N := congrArg Prod.snd he
  rcases digit_allowed i with h | h
  · rw [h, Nat.zero_mul] at hy
    omega
  · rw [h] at hx
    omega

private theorem vertical_inter (N : ℕ) (S : Finset (ℕ × ℕ)) (hN : 0 < N)
    (hz : (0, 0) ∈ S) (hs : ∀ g ∈ S, g.1 < N ∧ g.2 ≤ g.1) :
    (shiftedGrid N S ∪ horizontalStrip N) ∩ verticalStrip N =
      ({(2 * N, N)} : Finset (ℕ × ℕ)) := by
  unfold shiftedGrid horizontalStrip verticalStrip
  apply Finset.ext
  intro g
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hg, hv⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    have htN := Finset.mem_range.mp ht
    rcases Finset.mem_union.mp hg with hu | hh
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hi
      obtain ⟨px, py⟩ := hs p hp
      have hx : (dx i).val * N + p.1 = 2 * N := congrArg Prod.fst he
      have hy : (dy i).val * N + p.2 = N + t := congrArg Prod.snd he
      have ex : (dx i).val = 2 := block_eq px hN
        (show (dx i).val * N + p.1 = 2 * N + 0 by simpa only [Nat.add_zero] using hx)
      have ey : (dy i).val = 1 := block_eq (lt_of_le_of_lt py px) htN
        (show (dy i).val * N + p.2 = 1 * N + t by simpa only [Nat.one_mul] using hy)
      rw [ex] at hx
      rw [ey, Nat.one_mul] at hy
      have et : t = 0 := by omega
      rw [et, Nat.add_zero]
    · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hh
      have huN := Finset.mem_range.mp hu
      have hx : N + u = 2 * N := congrArg Prod.fst he
      exfalso
      omega
  · rintro rfl
    constructor
    · apply Finset.mem_union.mpr
      left
      refine Finset.mem_biUnion.mpr ⟨3, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨(0, 0), hz, ?_⟩
      change (2 * N + 0, 1 * N + 0) = (2 * N, N)
      simp only [Nat.add_zero, Nat.one_mul]
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN, by simp⟩

/-- Counting the union restores one duplicate at the translated origin. -/
theorem nextGrid_card (N : ℕ) (S : Finset (ℕ × ℕ)) (hN : 0 < N)
    (hz : (0,0) ∈ S) (hs : ∀ g ∈ S, g.1 < N ∧ g.2 ≤ g.1) :
    (nextGrid N S).card + 1 = 5 * S.card + 2 * N := by
  change ((shiftedGrid N S ∪ horizontalStrip N) ∪ verticalStrip N).card + 1 = _
  have he := Finset.card_union_add_card_inter (shiftedGrid N S ∪ horizontalStrip N)
    (verticalStrip N)
  rw [vertical_inter N S hN hz hs, Finset.card_singleton,
    Finset.card_union_of_disjoint (horizontal_disjoint N S hs), shiftedGrid_card N S hs,
    horizontalStrip_card, verticalStrip_card] at he
  rw [he]
  omega

end EmporerAllDimensions.DimensionFractal
