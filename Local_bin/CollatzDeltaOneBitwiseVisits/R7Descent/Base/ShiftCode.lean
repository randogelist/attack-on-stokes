-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Base.ShiftCentre
public import Mathlib.Data.Nat.ModEq

/-! A binary difference from sparse exceptions in the cumulative odd counts. -/

@[expose] public section
open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Rival

namespace CollatzLocal.Slide

def fee (L x j : ℕ) : ℕ := 2 ^ j * 3 ^ (L - oddCount x (j + 1))

def varies (x y L : ℕ) : Finset ℕ :=
  (range L).filter fun j => oddCount x (j + 1) ≠ oddCount y (j + 1)

theorem count_le (x t : ℕ) : oddCount x t ≤ t := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih => rw [oddCount]; omega

theorem accumulated (x L t : ℕ) (ht : t ≤ L) :
    3 ^ L * X x + ∑ i ∈ range t, fee L x i =
      2 ^ t * 3 ^ (L - oddCount x t) * X (advance x t) := by
  induction t with
  | zero => simp [oddCount, advance]
  | succ t ih =>
    have cmp : L - oddCount x t =
        L - oddCount x (t + 1) + advance x t % 2 := by
      have := count_le x (t + 1)
      rw [oddCount] at *
      unfold advance
      omega
    rw [sum_range_succ, ← Nat.add_assoc, ih (by omega), fee, cmp,
        pow_add, pow_succ (2 : ℕ) t]
    rw [show 2 ^ t * 2 * 3 ^ (L - oddCount x (t + 1)) * X (advance x (t + 1)) =
        2 ^ t * 3 ^ (L - oddCount x (t + 1)) * (2 * X (advance x (t + 1))) by ring, step]
    ring

theorem address_mod (x L : ℕ) :
    3 ^ L * X x + ∑ i ∈ range L, fee L x i ≡ 2 ^ L [MOD 2 * 2 ^ L] := by
  rw [accumulated _ _ _ le_rfl, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ L)]
  have a : 3 ≡ 1 [MOD 2] := by decide
  have b : X (advance x L) ≡ 1 [MOD 2] := by
    unfold X
    exact Nat.ModEq.modulus_mul_add
  simpa using ((a.pow (L - oddCount x L)).mul b).mul_left' (2 ^ L)

theorem read_gap (x d L : ℕ) :
    2 * (3 ^ L * d) + ∑ i ∈ varies x (x + d) L, fee L (x + d) i ≡
      ∑ i ∈ varies x (x + d) L, fee L x i [MOD 2 * 2 ^ L] := by
  let I := varies x (x + d) L
  have sub : I ⊆ range L := filter_subset _ _
  have e : ∑ j ∈ range L \ I, fee L (x + d) j = ∑ j ∈ range L \ I, fee L x j := by
    refine sum_congr rfl ?_
    intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    have eq : oddCount x (i + 1) = oddCount (x + d) (i + 1) := by
      by_contra k
      exact v (mem_filter.mpr ⟨u,k⟩)
    simp [fee, eq]
  have z := (address_mod (x + d) L).trans (address_mod x L).symm
  rw [← sum_sdiff sub, ← sum_sdiff sub (f := fee L x), e] at z
  have c : 3 ^ L * X (x + d) = 3 ^ L * X x + 2 * (3 ^ L * d) := by unfold X; ring
  rw [c, add_add_add_comm, ← Nat.add_assoc (3 ^ L * X x)] at z
  exact Nat.ModEq.add_left_cancel' _ z

theorem gap_identical {x y a b L : ℕ}
    (h : varies x (x + a) L = varies y (y + b) L)
    (p : ∀ i ∈ varies x (x + a) L, oddCount x (i + 1) = oddCount y (i + 1))
    (q : ∀ i ∈ varies x (x + a) L, oddCount (x + a) (i + 1) = oddCount (y + b) (i + 1)) :
    a ≡ b [MOD 2 ^ L] := by
  have z := read_gap y b L
  have p' : ∑ i ∈ varies x (x + a) L, fee L y i = ∑ i ∈ varies x (x + a) L, fee L x i :=
    sum_congr rfl fun i hi => by simp [fee, p i hi]
  have q' : ∑ i ∈ varies x (x + a) L, fee L (y + b) i =
      ∑ i ∈ varies x (x + a) L, fee L (x + a) i :=
    sum_congr rfl fun i hi => by simp [fee, q i hi]
  rw [← h, p', q'] at z
  have u := Nat.ModEq.add_right_cancel' _ ((read_gap x a L).trans z.symm)
  have cop : Nat.Coprime (2 ^ L) (3 ^ L) :=
    ((show Nat.Coprime 2 3 by decide).pow_left L).pow_right L
  exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) u)

end CollatzLocal.Slide
