import RHRed.GIGAGP.M149
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
The arithmetic of the five passes and the successor rule in sections
4.2 and 4.3 of Dirichlet_GRH_149.
-/
set_option autoImplicit false

namespace GPArithmetic.M149
open Finset

theorem U_mono (q : ℕ) : Monotone (U q) := by
  intro t u htu
  unfold U
  calc
    _ ≤ ∏ j ∈ (Icc 1 t).filter (fun j => Nat.Prime (q * j + 1)),
        (q * j + 1) ^ (u - j) :=
      prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun j _ => Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le_sub_right htu j))
    _ ≤ _ := by
      refine prod_le_prod_of_subset_of_one_le ?_ (fun _ _ => Nat.zero_le _)
        (fun _ _ _ => Nat.pow_pos (Nat.succ_pos _))
      intro j hj
      rw [mem_filter, mem_Icc] at hj ⊢
      exact ⟨⟨hj.1.1, hj.1.2.trans htu⟩, hj.2⟩

theorem comparison_of_le {q n : ℕ} (h : n ≤ q) : A q n ≤ B q n := by
  have ht : 2 * n ^ 2 ≤ n * (n + q) := by
    rw [show 2 * n ^ 2 = n * (n + n) by ring]
    exact Nat.mul_le_mul_left n (Nat.add_le_add_left h n)
  exact (U_mono q ht).trans (Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _)

namespace Program

def copies (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => copies p x + p

theorem copies_eq (p x : ℕ) : copies p x = x * p := by
  induction x with
  | zero => simp [copies]
  | succ x ih => rw [copies, ih, Nat.succ_mul]

def power (p x : ℕ) : ℕ → ℕ
  | 0 => x
  | a + 1 => copies p (power p x a)

theorem power_eq (p x a : ℕ) : power p x a = x * p ^ a := by
  induction a with
  | zero => simp [power]
  | succ a ih => rw [power, copies_eq, ih, pow_succ, Nat.mul_assoc]

/-- At candidate j, the remaining exponent is T - j. -/
def candidates (q T x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 =>
    let p := q * (k + 1) + 1
    let prev := candidates q T x k
    if 2 ≤ p ∧ p.minFac = p then power p prev (T - (k + 1)) else prev

theorem candidates_eq (q T x k : ℕ) :
    candidates q T x k = x * ∏ j ∈ Icc 1 k,
      if Nat.Prime (q * j + 1) then (q * j + 1) ^ (T - j) else 1 := by
  induction k with
  | zero => simp [candidates]
  | succ k ih =>
    rw [prod_Icc_succ_top (show 1 ≤ k + 1 by omega)]
    simp only [candidates, ← Nat.prime_def_minFac, ih, power_eq]
    split <;> simp [Nat.mul_assoc]

theorem pass_eq (q T x : ℕ) : candidates q T x T = x * U q T := by
  rw [candidates_eq, U, prod_filter]

def ordinary (q n : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => candidates q (n * (n + q)) (ordinary q n r) (n * (n + q))

theorem ordinary_eq (q n r : ℕ) : ordinary q n r = U q (n * (n + q)) ^ r := by
  induction r with
  | zero => simp [ordinary]
  | succ r ih => rw [ordinary, pass_eq, ih, pow_succ]

def lengths (q n : ℕ) : ℕ × ℕ :=
  (candidates q (2 * n ^ 2) 1 (2 * n ^ 2) + 1, ordinary q n 4 + 2)

theorem lengths_eq (q n : ℕ) : lengths q n = (A q n + 1, B q n + 2) := by
  simp only [lengths, pass_eq, ordinary_eq, one_mul, A, B]

theorem fails_iff (q n : ℕ) :
    (lengths q n).2 ≤ (lengths q n).1 ↔ B q n < A q n := by
  rw [lengths_eq]
  dsimp only
  omega

/-- Inside a diagonal increment q. At its end start the next even diagonal. -/
def advance (q n : ℕ) : ℕ × ℕ :=
  if n = 0 then (2, q) else (q + 1, n - 1)

def pair : ℕ → ℕ × ℕ
  | 0 => (2, 0)
  | i + 1 => advance (pair i).1 (pair i).2

theorem pair_admissible (i : ℕ) : Admissible (pair i).1 (pair i).2 := by
  induction i with
  | zero => unfold Admissible; decide
  | succ i ih =>
    unfold Admissible at *
    rw [pair]
    unfold advance
    split <;> dsimp only <;> omega

theorem along (i q n k : ℕ) (h : pair i = (q, n)) (hk : k ≤ n) :
    pair (i + k) = (q + k, n - k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.succ_eq_add_one k, ← Nat.add_assoc, pair, ih (by omega)]
    simp only [advance, if_neg (show n - k ≠ 0 by omega), Nat.sub_sub, Nat.add_assoc]

theorem diagonal (d : ℕ) : ∃ i, pair i = (2, 2 * d) := by
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i + 2 * d + 1, ?_⟩
    rw [pair, along i 2 (2*d) (2*d) hi le_rfl, Nat.sub_self]
    simp [advance, Nat.mul_succ, Nat.add_comm]

theorem cover {q n : ℕ} (h : Admissible q n) : ∃ i, pair i = (q, n) := by
  obtain ⟨i, hi⟩ := diagonal ((q + n - 2) / 2)
  unfold Admissible at h
  refine ⟨i + (q - 2), ?_⟩
  rw [along i _ _ (q - 2) hi (by omega)]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def Halts : Prop :=
  ∃ i, (lengths (pair i).1 (pair i).2).2 ≤ (lengths (pair i).1 (pair i).2).1

theorem halts_iff_search : Halts ↔ SearchHalts := by
  rw [searchHalts_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, _, pair_admissible i, (fails_iff _ _).mp hi⟩
  · rintro ⟨q, n, h, hbad⟩
    obtain ⟨i, hi⟩ := cover h
    exact ⟨i, by rw [hi]; exact (fails_iff q n).mpr hbad⟩

theorem nonhalt_iff_allGIGA : (¬ Halts) ↔ AllGIGA :=
  (not_congr halts_iff_search).trans search_nonhalt_iff_allGIGA

#print axioms nonhalt_iff_allGIGA
end Program
end GPArithmetic.M149
