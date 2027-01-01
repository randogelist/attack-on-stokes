/- Adapted from Level.Descent.Density.Last by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Time
public import FrozenDescent.Density.Bits

/-! A path staying high has a last minimum of the tilted running count. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

def Steep (p q z : ℕ) : Prop := ∀ n, Above p q n z

variable {x i j t p q : ℕ}

/-- From the last minimum, every positive prefix stays strictly above the line. -/
theorem steep_at_last (h : Low p q x t) (last : ∀ i, Low p q x i → i ≤ t) :
    Steep p q (advance x t) := by
  have future (n : ℕ) (hn : t < n) :
      q * oddCount x t + p * n < q * oddCount x n + p * t := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra! hy
      apply (Nat.not_le_of_lt hn) (last n ?_)
      intro i hi
      rcases le_or_gt i t with hle | hgt
      · have := h i hle
        omega
      rcases hi.eq_or_lt with rfl | lt
      · exact le_rfl
      · have := ih i lt hgt
        omega
  intro n k hk _
  have ht := future (t + k) (by omega)
  rw [joint, mul_add, mul_add] at ht
  omega

theorem last_cut (x : ℕ) (large : ∀ i, 128 ≤ advance x i)
    (hs : 43 * p ≤ 27 * q) (hq : 0 < q) :
    ∃ t, Low p q x t ∧ Steep p q (advance x t) := by
  classical
  let B := 200 * q * x
  let A := (range (B + 1)).filter (Low p q x)
  have mem (i : ℕ) : i ∈ A ↔ Low p q x i := by
    unfold A
    rw [mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have hp : advance x 0 < 2 ^ x := Nat.lt_two_pow_self
    have he := h.elapsed hs hq (Nat.zero_le i) hp
      (R := 0) ((show 2 ^ 0 + 47 ≤ 128 by decide).trans (large i))
    have hm : 0 < 200 * q - 317 * p := by omega
    have hl : i ≤ (200 * q - 317 * p) * i := Nat.le_mul_of_pos_left _ hm
    simp only [Nat.sub_zero, mul_zero, add_zero] at he
    exact mem_range.mpr (Nat.lt_succ_of_le (hl.trans he))
  have ne : A.Nonempty := ⟨0, (mem 0).mpr (low_zero p q x)⟩
  have h := (mem (A.max' ne)).mp (max'_mem A ne)
  exact ⟨_, h, steep_at_last h fun i hi => le_max' _ i ((mem i).mpr hi)⟩

end CollatzLocal.Descent
end
