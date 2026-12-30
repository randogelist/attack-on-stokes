import Mathlib

namespace CollatzDeltaOne.ShortRank

open Finset

/-- Put the affine correction in the first position of the word. -/
def letter (l k r w : ℕ) (j : Fin k) (x : Fin l) : ZMod (3 ^ (k + r)) :=
  (3 : ZMod (3 ^ (k + r))) ^ j.val * 4 ^ (l * (k - 1 - j.val) + x.val) +
    (if j.val = 0 then
      (3 : ZMod (3 ^ (k + r))) ^ k * (w : ZMod (3 ^ (k + r))) - 4 ^ (l * k) * 4
    else 0)

theorem sum_eq {l k r w : ℕ} (hk : 0 < k) (v : Fin k → Fin l)
    (h : ∑ j, letter l k r w j (v j) = 0) :
    4 ^ (l * k) * 4 ≡
      (∑ j : Fin k, 3 ^ j.val * 4 ^ (l * (k - 1 - j.val) + (v j).val)) + 3 ^ k * w
        [MOD 3 ^ (k + r)] := by
  let z : Fin k := ⟨0, hk⟩
  have sum_correction (c : ZMod (3 ^ (k + r))) :
      (∑ j : Fin k, if j.val = 0 then c else 0) = c := by
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro j _ hj
      exact if_neg (fun he => hj (Fin.ext he))
    · simp
  unfold letter at h
  rw [Finset.sum_add_distrib, sum_correction, ← add_sub_assoc] at h
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact (sub_eq_zero.mp h).symm

theorem low {l k r w : ℕ} (hk : 0 < k) (a : ZMod (3 ^ (k + r)))
    (ha : a * 3 = 0) (j : Fin k) (x : Fin l) :
    a * letter l k r w j x = 0 := by
  have hthree (n : ℕ) (hn : 0 < n) : a * 3 ^ n = 0 := by
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
    | succ n => rw [pow_succ', ← mul_assoc, ha, zero_mul]
  have hfour : a * 4 = a := by
    rw [show (4 : ZMod (3 ^ (k + r))) = 3 + 1 by norm_num,
      mul_add, ha, mul_one, zero_add]
  have hpow (n : ℕ) : a * 4 ^ n = a := by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, hfour]
  unfold letter
  by_cases hj : j.val = 0
  · rw [if_pos hj, mul_add, mul_sub, hj, pow_zero, one_mul, hpow,
      ← mul_assoc, hthree k hk, zero_mul, ← mul_assoc, hpow, hfour,
      zero_sub, add_neg_cancel]
  · rw [if_neg hj, add_zero, ← mul_assoc,
      hthree j.val (Nat.pos_of_ne_zero hj), zero_mul]

end CollatzDeltaOne.ShortRank
