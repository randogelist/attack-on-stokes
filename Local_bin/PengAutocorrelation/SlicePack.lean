import Ramps

/-!
# Packing a slice of the transport rectangles

On x + y = s the separation of the two affine images decreases at rate
a + b. Each nonempty slice therefore contributes its length times a + b
to the occupied part of the target bin [n, n+1]. The argument compares
the maps on individual pieces, allowing jumps between adjacent pieces.
-/

noncomputable section

namespace Peng.Ramps

open Finset

/-- Length in the x coordinate of a rectangle slice whose target
separation lies in [n, n+1]. -/
def pieceSlice (a b u v n x₀ x₁ y₀ y₁ s : ℝ) :=
  ramp (min (min x₁ (s-y₀)) ((b*s+v-u-n)/(a+b)) -
    max (max x₀ (s-y₁)) ((b*s+v-u-(n+1))/(a+b)))

theorem pieceSlice_nonneg (a b u v n x₀ x₁ y₀ y₁ s : ℝ) :
    0 ≤ pieceSlice a b u v n x₀ x₁ y₀ y₁ s :=
  le_max_left _ _

namespace SlicePack

variable {ι : Type*} {p : Finset ι} {lo hi A U : ι → ℝ}

/-- A positive length subinterval of the indicated source piece. -/
structure Cut (p : Finset ι) (lo hi : ι → ℝ) (i : ι) (x y : ℝ) : Prop where
  mem : i ∈ p
  lower : lo i ≤ x
  pos : x < y
  upper : y ≤ hi i

theorem Cut.active {i : ι} {x y : ℝ} (c : Cut p lo hi i x y) :
    lo i < hi i :=
  (c.lower.trans_lt c.pos).trans_le c.upper

/-- Nondegenerate pieces are ordered in both source and target. -/
def Ordered (p : Finset ι) (lo hi A U : ι → ℝ) : Prop :=
  ∀ i ∈ p, lo i < hi i → ∀ j ∈ p, lo j < hi j → i ≠ j →
    (hi i ≤ lo j ∧ affine (A i) (U i) (hi i) ≤ affine (A j) (U j) (lo j)) ∨
    (hi j ≤ lo i ∧ affine (A j) (U j) (hi j) ≤ affine (A i) (U i) (lo i))

theorem Cut.separate (ho : Ordered p lo hi A U)
    {i j : ι} {x y z t : ℝ} (c : Cut p lo hi i x y) (d : Cut p lo hi j z t)
    (hne : i ≠ j) : y ≤ z ∨ t ≤ x := by
  rcases ho i c.mem c.active j d.mem d.active hne with h | h
  · exact Or.inl (c.upper.trans (h.1.trans d.lower))
  · exact Or.inr (d.upper.trans (h.1.trans c.lower))

/-- Transport the order of two subintervals, including contact at endpoints. -/
theorem Cut.transport (hA : ∀ i ∈ p, 0 < A i) (ho : Ordered p lo hi A U)
    {i j : ι} {x y z t : ℝ} (c : Cut p lo hi i x y) (d : Cut p lo hi j z t)
    (hyz : y ≤ z) : affine (A i) (U i) y ≤ affine (A j) (U j) z := by
  have mono (k : ι) (hk : k ∈ p) : Monotone (affine (A k) (U k)) :=
    fun _ _ hab => add_le_add_left (mul_le_mul_of_nonneg_left hab (hA k hk).le) _
  by_cases hij : i = j
  · subst j
    exact mono i c.mem hyz
  rcases ho i c.mem c.active j d.mem d.active hij with h | h
  · exact (mono i c.mem c.upper).trans (h.2.trans (mono j d.mem d.lower))
  · exact False.elim ((not_lt_of_ge hyz)
      (d.pos.trans_le (d.upper.trans (h.1.trans (c.lower.trans c.pos.le)))))

/-- The subintervals on both axes encode the same range of x on x+y=s. -/
structure Pair (p : Finset ι) (lo hi : ι → ℝ) (q : ι × ι) (s x y : ℝ) : Prop where
  first : Cut p lo hi q.1 x y
  second : Cut p lo hi q.2 (s-y) (s-x)

def delta (A U : ι → ℝ) (s : ℝ) (q : ι × ι) (x : ℝ) :=
  affine (A q.2) (U q.2) (s-x) - affine (A q.1) (U q.1) x

theorem delta_width (A U : ι → ℝ) (s : ℝ) (q : ι × ι) (x y : ℝ) :
    delta A U s q x - delta A U s q y = (A q.1 + A q.2) * (y-x) := by
  unfold delta affine
  ring

variable {q r : ι × ι} {s x y z t : ℝ}

theorem Pair.separate (ho : Ordered p lo hi A U)
    (c : Pair p lo hi q s x y) (d : Pair p lo hi r s z t)
    (hne : q ≠ r) : y ≤ z ∨ t ≤ x := by
  by_cases h : q.1 = r.1
  · have h' : q.2 ≠ r.2 := fun he => hne (Prod.ext h he)
    rcases c.second.separate ho d.second h' with hs | hs
    · exact Or.inr (by linarith only [hs])
    · exact Or.inl (by linarith only [hs])
  · exact c.first.separate ho d.first h

theorem Pair.reverse (hA : ∀ i ∈ p, 0 < A i) (ho : Ordered p lo hi A U)
    (c : Pair p lo hi q s x y) (d : Pair p lo hi r s z t)
    (hyz : y ≤ z) : delta A U s r z ≤ delta A U s q y :=
  sub_le_sub (d.second.transport hA ho c.second (sub_le_sub_left hyz s))
    (c.first.transport hA ho d.first hyz)

/-- Left endpoint in the x coordinate, before discarding empty slices. -/
def left (lo hi A U : ι → ℝ) (n s : ℝ) (q : ι × ι) :=
  max (max (lo q.1) (s - hi q.2))
    ((A q.2 * s + U q.2 - U q.1 - (n+1)) / (A q.1 + A q.2))

/-- Right endpoint in the x coordinate, before discarding empty slices. -/
def right (lo hi A U : ι → ℝ) (n s : ℝ) (q : ι × ι) :=
  min (min (hi q.1) (s - lo q.2))
    ((A q.2 * s + U q.2 - U q.1 - n) / (A q.1 + A q.2))

variable {n : ℝ}

theorem active_pair (hq : q ∈ p ×ˢ p)
    (h : left lo hi A U n s q < right lo hi A U n s q) :
    Pair p lo hi q s (left lo hi A U n s q) (right lo hi A U n s q) := by
  obtain ⟨hi₀,hj₀⟩ := mem_product.mp hq
  have hx : max (lo q.1) (s - hi q.2) ≤ left lo hi A U n s q := le_max_left _ _
  have hy : right lo hi A U n s q ≤ min (hi q.1) (s - lo q.2) := min_le_left _ _
  exact ⟨⟨hi₀, (le_max_left _ _).trans hx, h, hy.trans (min_le_left _ _)⟩,
    ⟨hj₀, by linarith only [hy.trans (min_le_right _ _)], sub_lt_sub_left h s,
      by linarith only [(le_max_right _ _).trans hx]⟩⟩

theorem bin_bounds (hA : ∀ i ∈ p, 0 < A i) (hq : q ∈ p ×ˢ p)
    (h : left lo hi A U n s q < right lo hi A U n s q) :
    n ≤ delta A U s q (right lo hi A U n s q) ∧
    delta A U s q (right lo hi A U n s q) ≤ delta A U s q (left lo hi A U n s q) ∧
    delta A U s q (left lo hi A U n s q) ≤ n+1 := by
  obtain ⟨hi₀,hj₀⟩ := mem_product.mp hq
  have hp := add_pos (hA _ hi₀) (hA _ hj₀)
  have hl : (A q.2 * s + U q.2 - U q.1 - (n+1)) / (A q.1 + A q.2) ≤
      left lo hi A U n s q := le_max_right _ _
  have hr : right lo hi A U n s q ≤
      (A q.2 * s + U q.2 - U q.1 - n) / (A q.1 + A q.2) := min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold delta affine
    linarith only [(le_div_iff₀ hp).mp hr]
  · rw [← sub_nonneg, delta_width]
    exact mul_nonneg hp.le (sub_nonneg.mpr h.le)
  · unfold delta affine
    linarith only [(div_le_iff₀ hp).mp hl]

theorem packing (hA : ∀ i ∈ p, 0 < A i) (ho : Ordered p lo hi A U) (n s : ℝ) :
    (∑ q ∈ p ×ˢ p, (A q.1 + A q.2) *
      ramp (right lo hi A U n s q - left lo hi A U n s q)) ≤ 1 := by
  let X := left lo hi A U n s
  let Y := right lo hi A U n s
  let active := (p ×ˢ p).filter fun q => X q < Y q
  have hpair (q : ι × ι) (hq : q ∈ active) : Pair p lo hi q s (X q) (Y q) :=
    active_pair (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have H := pack active (fun q => delta A U s q (Y q)) (fun q => delta A U s q (X q))
    (show n ≤ n+1 by linarith)
    (fun q hq => bin_bounds hA (mem_filter.mp hq).1 (mem_filter.mp hq).2)
    (by
      intro q hq r hr hne
      rcases (hpair q hq).separate ho (hpair r hr) hne with h | h
      · exact Or.inr ((hpair q hq).reverse hA ho (hpair r hr) h)
      · exact Or.inl ((hpair r hr).reverse hA ho (hpair q hq) h))
  refine le_trans (le_of_eq ?_) (H.trans_eq (by ring))
  unfold active
  rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  change (A q.1 + A q.2) * max 0 (Y q - X q) = _
  split
  · rename_i h
    rw [max_eq_right (sub_nonneg.mpr h.le), delta_width]
  · rename_i h
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]

end SlicePack

/-- The images of all active rectangle slices fit in a single separation bin.
The pair order is required only for pieces of positive source length.
The result holds for every real bin origin and every real slice level. -/
theorem pieceSlice_packing {ι : Type*} (p : Finset ι) (lo hi A U : ι → ℝ)
    (hA : ∀ i ∈ p, 0 < A i) (_hspan : ∀ i ∈ p, lo i ≤ hi i)
    (ho : ∀ i ∈ p, lo i < hi i → ∀ j ∈ p, lo j < hi j → i ≠ j →
      (hi i ≤ lo j ∧ affine (A i) (U i) (hi i) ≤ affine (A j) (U j) (lo j)) ∨
      (hi j ≤ lo i ∧ affine (A j) (U j) (hi j) ≤ affine (A i) (U i) (lo i)))
    (n s : ℝ) :
    (∑ i ∈ p, ∑ j ∈ p, (A i + A j) *
      pieceSlice (A i) (A j) (U i) (U j) n (lo i) (hi i) (lo j) (hi j) s) ≤ 1 := by
  have H := SlicePack.packing (lo := lo) (hi := hi) (U := U) hA ho n s
  rw [sum_product] at H
  exact H

/-- Use one copy of the estimate for each sign of the separation. -/
theorem pieceSlice_packing_signed {ι : Type*} (p : Finset ι) (lo hi A U : ι → ℝ)
    (hA : ∀ i ∈ p, 0 < A i) (hspan : ∀ i ∈ p, lo i ≤ hi i)
    (ho : ∀ i ∈ p, lo i < hi i → ∀ j ∈ p, lo j < hi j → i ≠ j →
      (hi i ≤ lo j ∧ affine (A i) (U i) (hi i) ≤ affine (A j) (U j) (lo j)) ∨
      (hi j ≤ lo i ∧ affine (A j) (U j) (hi j) ≤ affine (A i) (U i) (lo i)))
    (n s : ℝ) :
    (∑ i ∈ p, ∑ j ∈ p, (A i + A j) *
      (pieceSlice (A i) (A j) (U i) (U j) n (lo i) (hi i) (lo j) (hi j) s +
       pieceSlice (A i) (A j) (U i) (U j) (-n-1) (lo i) (hi i) (lo j) (hi j) s)) ≤ 2 := by
  simp only [mul_add, sum_add_distrib]
  exact (add_le_add (pieceSlice_packing p lo hi A U hA hspan ho n s)
    (pieceSlice_packing p lo hi A U hA hspan ho (-n-1) s)).trans_eq (by norm_num)

end Peng.Ramps
