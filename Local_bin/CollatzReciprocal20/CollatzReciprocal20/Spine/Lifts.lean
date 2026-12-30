import CollatzReciprocal20.Spine.Residue

/-!
Only the odd count and endpoint residue of a finite parity word occur
in LiftTest. Neither an infinite orbit predicate nor a sample size is
used. Length L bounds the integer-valued test and scales the estimate.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP
open scoped Classical

noncomputable def row (L : ℕ) (g : ℕ → Prop) (h v : ℕ) :=
  ∑ k ∈ range L, bit (g (v + stride h * k))

theorem row_le (L : ℕ) (g : ℕ → Prop) (h v : ℕ) : row L g h v ≤ L := by
  calc
    _ ≤ ∑ _k ∈ range L, 1 := sum_le_sum (fun _ _ => bit_le _)
    _ = _ := by simp

private theorem row_one (L : ℕ) (g : ℕ → Prop) (h v : ℕ) :
    row L g h (v + stride h) + bit (g v) =
      row L g h v + bit (g (v + stride h * L)) := by
  induction L with
  | zero => simp [row]
  | succ L ih =>
    unfold row at ih ⊢
    rw [sum_range_succ, sum_range_succ, Nat.mul_succ (stride h) L,
      show v + (stride h * L + stride h) = v + stride h + stride h * L by omega]
    omega

/-- Replacing an endpoint by its representative costs at most one hit. -/
theorem row_mod {h v : ℕ} (L : ℕ) (g : ℕ → Prop) (hv : v < 2 * stride h) :
    row L g h v ≤ row L g h (v % stride h) + 1 ∧
    row L g h (v % stride h) ≤ row L g h v + 1 := by
  by_cases he : v < stride h
  · rw [Nat.mod_eq_of_lt he]
    omega
  have ha : v = v % stride h + stride h := by
    rw [Nat.mod_eq_sub_mod (le_of_not_gt he), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs := row_one L g h (v % stride h)
  rw [← ha] at hs
  have h₀ := bit_le (g (v % stride h))
  have h₁ := bit_le (g (v % stride h + stride h * L))
  omega

theorem first_period_lt {t a : ℕ} (ha : a ≤ period t) :
    orbit t a < 2 * stride (oddCount t a) := by
  have hu := orbit_scaled_upper t a
  have hq : 0 < (2:ℕ)^t := by positivity
  unfold period at ha
  have hh : a + 2^t < 6 * 2^t := by omega
  have he := Nat.mul_lt_mul_of_pos_left hh
    (by positivity : 0 < (3:ℕ)^oddCount t a)
  have hc : 2^t * orbit t a < 2^t * (2 * stride (oddCount t a)) := by
    refine lt_of_le_of_lt hu (lt_of_lt_of_eq he ?_)
    unfold stride
    ring
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.mul_le_mul_left _ h)) hc)

theorem orbit_period (t a k : ℕ) :
    orbit t (a + period t * k) = orbit t a + stride (oddCount t a) * k := by
  rw [show period t * k = 2^t * (3*k) by unfold period; ring,
    (oddCount_lift t a (3*k)).2]
  unfold stride
  ring

end CollatzRS20
