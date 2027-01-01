/- Adapted from Level.Descent.Density.Shape by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Last

/-! Three choices of slope reduce indefinite non-descent to a short search. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

def Shape (z : ℕ) : Prop :=
  (2 ^ 21000 ≤ z ∧ Steep 8 15 z) ∨
  (2 ^ 2100 ≤ z ∧ Steep 3 5 z) ∨ Steep 27 43 z

private theorem room (k : ℕ) (hk : 6 ≤ k) : 2 ^ k + 47 ≤ (2 : ℕ) ^ (k + 1) := by
  have : 47 ≤ (2 : ℕ) ^ k := (show 47 ≤ (2 : ℕ) ^ 6 by decide).trans
    (Nat.pow_le_pow_right (by decide) hk)
  rw [pow_succ]
  omega

private theorem brackets {z e : ℕ} (large : 128 ≤ z) (small : z < 2 ^ e) :
    ∃ r, r + 2 ≤ e ∧ z < 2 ^ (r + 2) ∧ 2 ^ r + 47 ≤ z := by
  have hz : z ≠ 0 := by omega
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((show 2 ^ 7 ≤ 128 by decide).trans large)
  have hu := Nat.log_lt_of_lt_pow hz small
  refine ⟨Nat.log 2 z - 1, by omega, ?_, ?_⟩
  · rw [show Nat.log 2 z - 1 + 2 = (Nat.log 2 z).succ by omega]
    exact Nat.lt_pow_succ_log_self (by decide) _
  · apply le_trans (room _ (by omega))
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.pow_log_le_self _ hz

theorem find_shape {x : ℕ} (hx : x < 2 ^ 238000)
    (large : ∀ i, 128 ≤ advance x i) :
    ∃ t < 2230000, Shape (advance x t) ∧ gain x t ≤ 1 ∧
      (advance x t : ℝ) ≤ gain x t * x + 47 := by
  obtain ⟨i, hi, si⟩ := last_cut x large (p := 8) (q := 15) (by decide) (by decide)
  by_cases a : 2 ^ 21000 ≤ advance x i
  · have h := hi.elapsed (by decide) (by decide) (Nat.zero_le i)
      (H := 238000) hx ((room 20999 (by decide)).trans a)
    exact ⟨i, by omega, .inl ⟨a,si⟩, hi.mild (by decide) (by decide), hi.offset (by decide) (by decide)⟩
  obtain ⟨r,hr,ru,rl⟩ := brackets (large i) (lt_of_not_ge a)
  have ea := hi.elapsed (by decide) (by decide) (Nat.zero_le i) (H := 238000) hx rl
  obtain ⟨j, hj, sj⟩ := last_cut x large (p := 3) (q := 5) (by decide) (by decide)
  have ij : i ≤ j := by
    by_contra! lt
    have := sj (i - j) (i - j) (by omega) le_rfl
    have := hi.left lt.le
    omega
  by_cases b : 2 ^ 2100 ≤ advance x j
  · have h := hj.elapsed (by decide) (by decide) ij ru ((room 2099 (by decide)).trans b)
    exact ⟨j, by omega, .inr (.inl ⟨b,sj⟩), hj.mild (by decide) (by decide), hj.offset (by decide) (by decide)⟩
  obtain ⟨s,hs,su,sl⟩ := brackets (large j) (lt_of_not_ge b)
  have eb := hj.elapsed (by decide) (by decide) ij ru sl
  obtain ⟨k, hk, sk⟩ := last_cut x large (p := 27) (q := 43) (by decide) (by decide)
  have jk : j ≤ k := by
    by_contra! lt
    have := sk (j - k) (j - k) (by omega) le_rfl
    have := hj.left lt.le
    omega
  have ec := hk.elapsed (by decide) (by decide) jk su (R := 6)
    ((show 2 ^ 6 + 47 ≤ 128 by decide).trans (large k))
  exact ⟨k, by omega, .inr (.inr sk), hk.mild (by decide) (by decide), hk.offset (by decide) (by decide)⟩

end CollatzLocal.Descent
end
