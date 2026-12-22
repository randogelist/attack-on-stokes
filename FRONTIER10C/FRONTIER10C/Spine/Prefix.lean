import Mathlib

/-!
Binary prefixes and synchronized factorial cutoffs.
Depth zero is the empty prefix with sentinel 1. The analytic series uses
the nonempty prefixes, hence starts at depth one.
-/

set_option autoImplicit false

namespace FRONTIER10C

abbrev Path := ℕ → Bool

/-- The leading 1 followed by the first n bits of w, read in base two. -/
def key (w : Path) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * key w n + (if w n then 1 else 0)

def marker (w : Path) (n : ℕ) : ℕ := Nat.factorial (key w n)
def cutoff (n : ℕ) : ℕ := Nat.factorial (2 ^ n)
def Before (a b : Path) : Prop := ∃ n : ℕ, key a n < key b n

theorem key_step (w : Path) (n : ℕ) :
    2 * key w n ≤ key w (n + 1) ∧ key w (n + 1) ≤ 2 * key w n + 1 := by
  have hd : key w (n+1) = 2 * key w n + (if w n then 1 else 0) := by
    rw [key]
  rw [hd]
  cases hbit : w n <;> simp [hbit] <;> omega

theorem key_bounds (w : Path) (n : ℕ) :
    2 ^ n ≤ key w n ∧ key w n < 2 ^ (n + 1) := by
  induction n with
  | zero => simp [key]
  | succ n ih =>
    obtain ⟨hl, hu⟩ := key_step w n
    have h₁ := pow_succ (2 : ℕ) n
    have h₂ := pow_succ (2 : ℕ) (n + 1)
    change 2 ^ (n + 1) ≤ key w (n + 1) ∧ key w (n + 1) < 2 ^ (n + 1 + 1)
    omega

theorem key_pos (w : Path) (n : ℕ) : 0 < key w n :=
  lt_of_lt_of_le (by positivity) (key_bounds w n).1

theorem key_strict (w : Path) : StrictMono (key w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_of_lt_of_le (by have hp := key_pos w n; omega) (key_step w n).1

theorem key_order_persists {a b : Path} {n m : ℕ}
    (h : key a n < key b n) (hm : n ≤ m) : key a m < key b m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    simpa only [hn] using h
  | succ m ih =>
    by_cases hn : n = m + 1
    · simpa only [hn] using h
    · have hp := ih (by omega)
      have hu := (key_step a m).2
      have hl := (key_step b m).1
      change key a (m + 1) < key b (m + 1)
      omega

theorem key_ext {a b : Path} (h : ∀ n : ℕ, key a n = key b n) : a = b := by
  funext n
  have he := h (n + 1)
  simp only [key, h n] at he
  have hb : (if a n then (1 : ℕ) else 0) = (if b n then 1 else 0) :=
    Nat.add_left_cancel he
  cases ha : a n <;> cases hc : b n <;> simp [ha, hc] at hb ⊢

theorem before_or_eq_or_before (a b : Path) : Before a b ∨ a = b ∨ Before b a := by
  by_cases hab : Before a b
  · exact Or.inl hab
  by_cases hba : Before b a
  · exact Or.inr (Or.inr hba)
  refine Or.inr (Or.inl (key_ext fun n => le_antisymm ?_ ?_))
  · exact le_of_not_gt (fun h => hba ⟨n, h⟩)
  · exact le_of_not_gt (fun h => hab ⟨n, h⟩)

theorem before_irrefl (w : Path) : ¬ Before w w := by
  rintro ⟨n, h⟩
  exact (lt_irrefl _) h

theorem before_trans {a b c : Path} (hab : Before a b) (hbc : Before b c) :
    Before a c := by
  obtain ⟨n, hn⟩ := hab
  obtain ⟨m, hm⟩ := hbc
  exact ⟨max n m, lt_trans (key_order_persists hn (le_max_left n m))
    (key_order_persists hm (le_max_right n m))⟩

private theorem factorial_step {i j : ℕ} (h : i < j) :
    (i + 1) * Nat.factorial i ≤ Nat.factorial j := by
  rw [← Nat.factorial_succ]
  exact Nat.factorial_le (Nat.succ_le_of_lt h)

private theorem factorial_lt_pos {i j : ℕ} (hi : 0 < i) (h : i < j) :
    Nat.factorial i < Nat.factorial j := by
  calc
    Nat.factorial i = 1 * Nat.factorial i := (one_mul _).symm
    _ < (i + 1) * Nat.factorial i :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos i)
    _ ≤ Nat.factorial j := factorial_step h

theorem marker_pos (w : Path) (n : ℕ) : 0 < marker w n := Nat.factorial_pos _
theorem cutoff_pos (n : ℕ) : 0 < cutoff n := Nat.factorial_pos _

theorem cutoff_factor (n : ℕ) :
    cutoff n = 2 ^ n * Nat.factorial (2 ^ n - 1) := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  have he : 2 ^ n - 1 + 1 = (2 : ℕ) ^ n := Nat.sub_add_cancel hp
  have hf := Nat.factorial_succ (2 ^ n - 1)
  rw [he] at hf
  exact hf

theorem marker_bounds (w : Path) (n : ℕ) :
    cutoff n ≤ marker w n ∧ marker w n < cutoff (n + 1) :=
  ⟨Nat.factorial_le (key_bounds w n).1,
    factorial_lt_pos (key_pos w n) (key_bounds w n).2⟩

theorem cutoff_strict : StrictMono cutoff := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := marker_bounds (fun _ => false) n
  exact lt_of_le_of_lt h.1 h.2

theorem marker_strict (w : Path) : StrictMono (marker w) :=
  fun i j h => factorial_lt_pos (key_pos w i) (key_strict w h)

/-- The marker of depth n is the unique marker in its half-open band. -/
theorem marker_band_iff (w : Path) (m n : ℕ) :
    (cutoff n ≤ marker w m ∧ marker w m < cutoff (n + 1)) ↔ m = n := by
  constructor
  · rintro ⟨hl, hu⟩
    rcases lt_trichotomy m n with h | h | h
    · have hc := cutoff_strict.monotone (Nat.succ_le_of_lt h)
      exact False.elim ((not_lt_of_ge hl) (lt_of_lt_of_le (marker_bounds w m).2 hc))
    · exact h
    · have hc := cutoff_strict.monotone (Nat.succ_le_of_lt h)
      exact False.elim ((not_lt_of_ge (hc.trans (marker_bounds w m).1)) hu)
  · rintro rfl
    exact marker_bounds w _

theorem marker_separation {a b : Path} {n : ℕ} (h : key a n < key b n) :
    (key a n + 1) * marker a n ≤ marker b n := factorial_step h

theorem marker_growth (w : Path) (n : ℕ) :
    (2 ^ n + 1) * marker w n ≤ marker w (n + 1) := by
  have h := key_strict w (Nat.lt_succ_self n)
  exact le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (key_bounds w n).1))
    (factorial_step h)

theorem before_eventually {a b : Path} (h : Before a b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (2 ^ n + 1) * marker a n ≤ marker b n := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  exact le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (key_bounds a n).1))
    (marker_separation (key_order_persists hN hn))

/-- If the total degree is below 2^n, a product of that many earlier
markers contributes only to degrees strictly below the current cutoff. -/
theorem degree_below_cutoff {d n : ℕ} (hd : d < 2 ^ n) :
    d * Nat.factorial (2 ^ n - 1) < cutoff n := by
  rw [cutoff_factor]
  exact Nat.mul_lt_mul_of_pos_right hd (Nat.factorial_pos _)

end FRONTIER10C
