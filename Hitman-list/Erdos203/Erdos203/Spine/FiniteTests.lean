import Erdos203.Spine.Selection
import Erdos203.Spine.PrimeImage

set_option autoImplicit false

namespace Erdos203

/-- Only the primes up to B are inspected here. -/
def Survives (m B : ℕ) : Prop :=
  m.Coprime 6 ∧ ∀ p ≤ B, Nat.Prime p → core6 (p - 1) ≠ m

instance (m B : ℕ) : Decidable (Survives m B) := by
  unfold Survives
  infer_instance

/-- A finite Boolean test. M bounds the candidates, B bounds the primes. -/
def primeTest (M B : ℕ) : Bool := decide (∃ m ≤ M, Survives m B)

theorem isWitness_iff_survives (m : ℕ) : IsWitness m ↔ ∀ B, Survives m B := by
  rw [isWitness_iff_omitted]
  constructor
  · rintro ⟨hc, h⟩ B
    exact ⟨hc, fun p _ hp => h p hp⟩
  · intro h
    exact ⟨(h 0).1, fun p hp => (h p).2 p (Nat.le_refl _) hp⟩

theorem bounded_iff_primeTest (M : ℕ) :
    (∃ m ≤ M, IsWitness m) ↔ ∀ B, primeTest M B = true := by
  have down : ∀ m n N, n ≤ N → Survives m N → Survives m n := by
    intro m n N hn h
    exact ⟨h.1, fun p hp => h.2 p (Nat.le_trans hp hn)⟩
  have sel := bounded_selection Survives down M
  constructor
  · rintro ⟨m, hm, hw⟩ B
    unfold primeTest
    exact decide_eq_true ⟨m, hm, (isWitness_iff_survives m).mp hw B⟩
  · intro h
    have hh : ∀ B, ∃ m ≤ M, Survives m B := by
      intro B
      exact of_decide_eq_true (h B)
    obtain ⟨m, hm, hs⟩ := sel.mpr hh
    exact ⟨m, hm, (isWitness_iff_survives m).mpr hs⟩

/-- A single prime factor suffices for one cell. Its square is bounded by the value. -/
def SmallFactor (n : ℕ) : Prop :=
  ∃ p < n, Nat.Prime p ∧ p ∣ n ∧ p ^ 2 ≤ n

theorem smallFactor_iff {n : ℕ} (hn : 2 ≤ n) : SmallFactor n ↔ ¬ n.Prime := by
  constructor
  · rintro ⟨p, hlt, hp, hd, _⟩ hprime
    exact (hprime.eq_one_or_self_of_dvd p hd).elim hp.ne_one (ne_of_lt hlt)
  · intro h
    have h1 : 1 < n := hn
    exact ⟨n.minFac, (Nat.not_prime_iff_minFac_lt hn).mp h,
      Nat.minFac_prime (ne_of_gt h1), Nat.minFac_dvd n,
      Nat.minFac_sq_le_self (Nat.lt_trans Nat.zero_lt_one h1) h⟩

/-- Factors can vary by cell and by stage. No periodicity or fixed list is required. -/
def CoveredBox (m N : ℕ) : Prop :=
  m.Coprime 6 ∧ ∀ k ≤ N, ∀ l ≤ N, SmallFactor (2 ^ k * 3 ^ l * m + 1)

private theorem cell_ge_two {m : ℕ} (hc : m.Coprime 6) (k l : ℕ) :
    2 ≤ 2 ^ k * 3 ^ l * m + 1 := by
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro he
    subst m
    exact (by decide : ¬ Nat.Coprime 0 6) hc
  have h2 : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
  have h3 : 0 < (3 : ℕ) ^ l := Nat.pow_pos (by decide)
  exact Nat.succ_le_succ (Nat.mul_pos (Nat.mul_pos h2 h3) hm)

theorem isWitness_iff_boxes (m : ℕ) : IsWitness m ↔ ∀ N, CoveredBox m N := by
  constructor
  · rintro ⟨hc, hn⟩ N
    refine ⟨hc, ?_⟩
    intro k _ l _
    exact (smallFactor_iff (cell_ge_two hc k l)).mpr (hn k l)
  · intro h
    have hc := (h 0).1
    refine ⟨hc, ?_⟩
    intro k l
    exact (smallFactor_iff (cell_ge_two hc k l)).mp
      ((h (max k l)).2 k (Nat.le_max_left _ _) l (Nat.le_max_right _ _))

theorem bounded_iff_boxes (M : ℕ) :
    (∃ m ≤ M, IsWitness m) ↔ ∀ N, ∃ m ≤ M, CoveredBox m N := by
  have down : ∀ m n N, n ≤ N → CoveredBox m N → CoveredBox m n := by
    intro m n N hn h
    exact ⟨h.1, fun k hk l hl => h.2 k (Nat.le_trans hk hn) l (Nat.le_trans hl hn)⟩
  simp only [isWitness_iff_boxes]
  exact bounded_selection CoveredBox down M

end Erdos203
