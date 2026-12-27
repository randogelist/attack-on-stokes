import HLChan.Signed599.Spine.Dyadic
import Mathlib.Data.Finset.Max

/-! Correctness of the finite word enumeration and the integer index scales. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical

namespace MasterPackage.HardyLittlewood.Signed599

/-- Every list of the designated length over the alphabet occurs, including repeats. -/
theorem mem_words_iff (n : ℕ) (s : Finset ℕ) (xs : List ℕ) :
    xs ∈ words n s ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ s := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ n ih =>
    rw [words, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hx⟩
      obtain ⟨ys, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hlen, hmem⟩ := (ih ys).mp hy
      refine ⟨by rw [List.length_cons, hlen], ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hmem b hb'
    · rintro ⟨hlen, hmem⟩
      cases xs with
      | nil => simp at hlen
      | cons a ys =>
        refine ⟨a, hmem a (by simp), Finset.mem_image.mpr ⟨ys, ?_, rfl⟩⟩
        exact (ih ys).mpr ⟨by simpa using hlen,
          fun b hb => hmem b (List.mem_cons.mpr (Or.inr hb))⟩

theorem floorRoot_pow_le {d : ℕ} (hd : 0 < d) (n : ℕ) :
    floorRoot d n ^ d ≤ n := by
  let S := (Finset.range (n + 1)).filter fun a => a ^ d ≤ n
  have hs : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩⟩
    change (0 : ℕ) ^ d ≤ n
    simp [zero_pow hd.ne']
  have hm := Finset.max'_mem S hs
  have he : S.sup id = S.max' hs := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := id) hm)
    exact fun a ha => Finset.le_max' S a ha
  change (S.sup id) ^ d ≤ n
  rw [he]
  exact (Finset.mem_filter.mp hm).2

/-- For positive degrees the cut at n in the finite search loses no candidates. -/
theorem le_floorRoot_iff {d : ℕ} (hd : 0 < d) (n a : ℕ) :
    a ≤ floorRoot d n ↔ a ^ d ≤ n := by
  constructor
  · intro h
    exact (Nat.pow_le_pow_left h d).trans (floorRoot_pow_le hd n)
  · intro h
    have ha : a ≤ a ^ d := by
      by_cases hz : a = 0
      · subst a
        exact Nat.zero_le _
      · simpa only [pow_one] using
          Nat.pow_le_pow_right (show 0 < a by omega) (show 1 ≤ d from hd)
    have hm : a ∈ (Finset.range (n + 1)).filter (fun b => b ^ d ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ha.trans h)), h⟩
    exact Finset.le_sup (f := id) hm

theorem floorRoot_bounds {d : ℕ} (hd : 0 < d) (n : ℕ) :
    floorRoot d n ^ d ≤ n ∧ n < (floorRoot d n + 1) ^ d := by
  refine ⟨floorRoot_pow_le hd n, ?_⟩
  apply lt_of_not_ge
  intro h
  have hle := (le_floorRoot_iff hd n _).mpr h
  omega

theorem ceilRoot_le_iff {d : ℕ} (hd : 0 < d) (n a : ℕ) :
    ceilRoot d n ≤ a ↔ n ≤ a ^ d := by
  cases n with
  | zero => simp [ceilRoot]
  | succ m =>
    rw [ceilRoot, if_neg (Nat.succ_ne_zero m)]
    change floorRoot d m < a ↔ m < a ^ d
    rw [← not_le, ← not_le, le_floorRoot_iff hd]

theorem ceilRoot_bounds {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (ceilRoot d n - 1) ^ d < n ∧ n ≤ ceilRoot d n ^ d := by
  refine ⟨?_, (ceilRoot_le_iff hd n _).mp le_rfl⟩
  rw [ceilRoot, if_neg hn.ne', Nat.add_sub_cancel]
  exact lt_of_le_of_lt (floorRoot_pow_le hd (n - 1)) (by omega)

theorem lengthX_ge {i N : ℕ} (hi : 0 < i) (hN : 1 ≤ N) : N ≤ lengthX i N := by
  have ha : N ≤ floorRoot i (N ^ (i + 1)) :=
    (le_floorRoot_iff hi _ _).mpr (Nat.pow_le_pow_right hN (Nat.le_succ i))
  have hr : N ≤ root i N := by
    unfold root
    calc
      N ≤ 2 * floorRoot i (N ^ (i + 1)) + 1 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  rw [lengthX, sq]
  exact hr.trans (Nat.le_mul_of_pos_right _ (hN.trans hr))

theorem numerator_lt_denominator (i : ℕ) : numerator i < denominator i := by
  rw [numerator, denominator, pow_succ]
  have h := reverseBits_lt i i
  omega

theorem widthB_bounds (i N : ℕ) :
    (widthB i N - 1) ^ denominator i < lengthX i N ^ numerator i ∧
      lengthX i N ^ numerator i ≤ widthB i N ^ denominator i := by
  have hx := lengthX_pos i N
  exact ceilRoot_bounds (d := denominator i) (n := lengthX i N ^ numerator i)
    (by unfold denominator; positivity) (by positivity)

theorem widthB_range (i N : ℕ) : 1 ≤ widthB i N ∧ widthB i N ≤ lengthX i N := by
  have hd : 0 < denominator i := by unfold denominator; positivity
  have hx := lengthX_pos i N
  constructor
  · unfold widthB ceilRoot
    rw [if_neg (show lengthX i N ^ numerator i ≠ 0 by positivity)]
    omega
  · exact (ceilRoot_le_iff hd (lengthX i N ^ numerator i) (lengthX i N)).mpr
      (Nat.pow_le_pow_right hx (numerator_lt_denominator i).le)

end MasterPackage.HardyLittlewood.Signed599
end
