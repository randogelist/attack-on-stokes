import CollatzReciprocal20.Spine.Word

/-!
For each fixed count h, multiply the endpoint by 2^t and add 3^h.
This permutation removes both the inverse power of two and the translation
for starts in class 2. The other classes account for the two other lifts.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP

/-- Count of reverse words in one numerator class. No orbit enters this definition. -/
def offsetCount (t h x : ℕ) : ℕ :=
  ∑ w : BWord t, if wordOnes w = h ∧ wordNum w ≡ x [MOD stride h] then 1 else 0

def threeLifts (t h x : ℕ) : ℕ :=
  offsetCount t h x + offsetCount t h (x + 3^h) + offsetCount t h (x + 3^h * 2)

def coord (t h v : ℕ) : ℕ := (2^t * v + 3^h) % stride h

theorem stride_pos (h : ℕ) : 0 < stride h := by unfold stride; positivity

theorem stride_coprime (h t : ℕ) : (stride h).Coprime (2^t) := by
  rw [stride, ← pow_succ']
  exact ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _

theorem coord_inj (t h : ℕ) : Set.InjOn (coord t h) ↑(range (stride h)) := by
  intro u hu v hv he
  have hc : 2^t * u + 3^h ≡ 2^t * v + 3^h [MOD stride h] := he
  have hm := Nat.ModEq.add_right_cancel' _ hc
  have hh : u ≡ v [MOD stride h] :=
    Nat.ModEq.cancel_left_of_coprime (stride_coprime h t) hm
  exact hh.eq_of_lt_of_lt (mem_range.mp hu) (mem_range.mp hv)

theorem coord_image (t h : ℕ) :
    (range (stride h)).image (coord t h) = range (stride h) := by
  refine eq_of_subset_of_card_le ?_ (card_image_of_injOn (coord_inj t h)).symm.le
  intro x hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ (stride_pos h))

private theorem num_coord (t a h : ℕ) (ha : oddCount t a = h) :
    wordNum (parityWord t a) ≡
      coord t h (orbit t a) + 3^h * (2 - a%3) [MOD stride h] := by
  have he : 2^t * orbit t a + 3^h + 3^h * (2-a%3) =
      wordNum (parityWord t a) + stride h * (a/3+1) := by
    rw [word_affine, ha, stride]
    have hk : a + 1 + (2-a%3) = 3 * (a/3+1) := by omega
    calc
      _ = wordNum (parityWord t a) + 3^h * (a + 1 + (2-a%3)) := by ring
      _ = _ := by rw [hk]; ring
  symm
  unfold coord
  refine ((Nat.mod_modEq (2^t * orbit t a + 3^h) (stride h)).add_right
    (3^h * (2-a%3))).trans ?_
  rw [he, Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl

private theorem entry_iff_offset (t i h v : ℕ) (hv : v < stride h) :
    entry t i = (h,v) ↔
      wordOnes (parityWord t (i+1)) = h ∧
      wordNum (parityWord t (i+1)) ≡
        coord t h v + 3^h * (2 - (i+1)%3) [MOD stride h] := by
  rw [entry, Prod.mk.injEq, wordOnes_parityWord]
  refine and_congr_right fun hh => ?_
  rw [tag, hh]
  have hu := num_coord t (i+1) h hh
  have hc : coord t h (orbit t (i+1) % stride h) = coord t h (orbit t (i+1)) :=
    ((Nat.mod_modEq _ (stride h)).mul_left (2^t)).add_right (3^h)
  constructor
  · intro hv'
    rw [← hv', hc]
    exact hu
  · intro hx
    have hm := Nat.ModEq.add_right_cancel' _ (hu.symm.trans hx)
    apply coord_inj t h (mem_range.mpr (Nat.mod_lt _ (stride_pos h))) (mem_range.mpr hv)
    rw [hc]
    exact hm.eq_of_lt_of_lt (Nat.mod_lt _ (stride_pos h)) (Nat.mod_lt _ (stride_pos h))

private def hit {t : ℕ} (h x : ℕ) (w : BWord t) (c : ℕ) : ℕ :=
  if wordOnes w = h ∧ wordNum w ≡ x + 3^h * (2-c) [MOD stride h] then 1 else 0

theorem fullCount_offset (t h v : ℕ) (hv : v < stride h) :
    fullCount t (h,v) = threeLifts t h (coord t h v) := by
  calc
    _ = ∑ i ∈ range (period t), if entry t i = (h,v) then (1:ℕ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] <;> rfl
    _ = ∑ i ∈ range (period t), hit h (coord t h v) (parityWord t (i+1)) ((i+1)%3) := by
      refine sum_congr rfl ?_
      intro i _
      unfold hit
      simp only [entry_iff_offset t i h v hv]
    _ = ∑ w : BWord t, ∑ c ∈ range 3, hit h (coord t h v) w c :=
      sum_word_class t (hit h (coord t h v))
    _ = _ := by
      unfold threeLifts offsetCount
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro w _
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
      simp [hit, add_comm, add_left_comm, add_assoc]

theorem restrictedCount_offset (t h v : ℕ) (hv : v < stride h) :
    restrictedCount t (h,v) = offsetCount t h (coord t h v) := by
  let f (w : BWord t) (c : ℕ) := if c = 2 then hit h (coord t h v) w c else 0
  calc
    _ = ∑ i ∈ range (period t), if entry t i = (h,v) then
          (if (i+1)%3 = 2 then (1:ℕ) else 0) else 0 := by
      rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] <;> rfl
    _ = ∑ i ∈ range (period t), f (parityWord t (i+1)) ((i+1)%3) := by
      refine sum_congr rfl ?_
      intro i _
      by_cases hc : (i+1)%3 = 2
      · simp only [f, hit, entry_iff_offset t i h v hv, hc, if_true]
      · simp [f, hc]
    _ = ∑ w : BWord t, ∑ c ∈ range 3, f w c := sum_word_class t f
    _ = _ := by
      unfold offsetCount
      refine sum_congr rfl ?_
      intro w _
      simp [sum_range_succ, f, hit]

end CollatzRS20
