/- Adapted from Level.Descent.Coupling.Ties by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Particles
public import Mathlib.Data.Nat.Dist

/-! # Merging two particles at the same level -/

@[expose] public section

namespace Fuse

open Finset

/-- Both particles read the same bits. The final particles agree in both coordinates. -/
private inductive Meet : Pt → Pt → ℕ → Prop where
  | done {p q : Pt} (h : p = q) : Meet p q 0
  | bit {p q : Pt} {b n : ℕ} (hb : b < 2) (tail : Meet (adv b p) (adv b q) n) :
      Meet p q (n + 1)

private theorem Meet.swap {p q : Pt} {n : ℕ} (h : Meet p q n) : Meet q p n := by
  induction h with
  | done e => exact .done e.symm
  | bit hb _ ih => exact .bit hb ih

/-- Stop as soon as the two chosen particles coalesce. Other collisions can only help. -/
private theorem Meet.execute {p q : Pt} {n : ℕ} (h : Meet p q n)
    {A : SetP} (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) (a : ℝ) :
    ∃ (B : SetP) (z : ℝ) (i : ℕ), i ≤ n ∧ Flight A a i B z ∧ B.card < A.card := by
  induction h generalizing A a with
  | done e => exact (hne e).elim
  | @bit p q b n hb _ ih =>
    by_cases hcol : adv b p = adv b q
    · refine ⟨_, _, 1, Nat.succ_le_succ (Nat.zero_le n), Flight.one A a hb, ?_⟩
      apply lt_of_le_of_ne (push_card A b)
      intro heq
      have hi : Set.InjOn (adv b) (A : Set Pt) := Finset.card_image_iff.mp heq
      exact hne (hi hp hq hcol)
    obtain ⟨B, z, i, hi, hf, hc⟩ := ih (mem_push hp b) (mem_push hq b) hcol (root a b)
    exact ⟨B, z, i + 1, Nat.succ_le_succ hi, .cons hb hf, hc.trans_le (push_card A b)⟩

private theorem choose_parity (p : Pt) {r : ℕ} (hr : r < 2) :
    ∃ b < 2, lift p b % 2 = r := by
  have h := adv_complement p
  by_cases h0 : lift p 0 % 2 = r
  · exact ⟨0, by decide, h0⟩
  · exact ⟨1, by decide, by omega⟩

private theorem adv_even {p : Pt} {b : ℕ} (h : lift p b % 2 = 0) :
    (adv b p).1 = p.1 ∧ 2 * (adv b p).2 = lift p b := by
  constructor
  · rw [adv_level, h, add_zero]
  · simpa only [h, pow_zero, one_mul, add_zero] using adv_state p b

private theorem adv_odd {p : Pt} {b : ℕ} (h : lift p b % 2 = 1) :
    (adv b p).1 = p.1 + 1 ∧ 2 * (adv b p).2 = 3 * lift p b + 1 := by
  constructor
  · rw [adv_level, h]
  · simpa only [h, pow_one] using adv_state p b

private theorem equal_lifts {p q : Pt} (he : p.1 = q.1) (b : ℕ) :
    lift p b + q.2 = lift q b + p.2 := by
  simp only [lift, he]
  omega

/-- With a level gap of one, the new input adds three times as much to the first state. -/
private theorem triple_lifts {p q : Pt} (he : p.1 = q.1 + 1) (b : ℕ) :
    lift p b + 3 * q.2 = 3 * lift q b + p.2 := by
  simp only [lift, he, pow_succ]
  ring

private theorem split_parities {p q : Pt} (he : p.1 = q.1) (hd : p.2 % 2 ≠ q.2 % 2) :
    ∃ b < 2, (adv b p).1 = (adv b q).1 + 1 ∧
      2 * (adv b p).2 + 3 * q.2 = 6 * (adv b q).2 + 3 * p.2 + 1 := by
  obtain ⟨b, hb, hp⟩ := choose_parity p (by decide : 1 < 2)
  have hl := equal_lifts he b
  have hq : lift q b % 2 = 0 := by omega
  obtain ⟨hp₁, hp₂⟩ := adv_odd hp
  obtain ⟨hq₁, hq₂⟩ := adv_even hq
  exact ⟨b, hb, by omega, by omega⟩

/-- The lower state reads even, even, odd. The upper one reads odd, even, even.
These are exactly the parity patterns of 4 and 5 modulo 8. -/
private theorem adjacent {p q : Pt} (he : p.1 = q.1) (hd : p.2 = q.2 + 1) :
    Meet p q 3 := by
  obtain ⟨b, hb, he₁, hd₁⟩ := split_parities he (by omega)
  have h₁ : (adv b p).2 = 3 * (adv b q).2 + 2 := by omega
  obtain ⟨c, hc, hq⟩ := choose_parity (adv b q) (by decide : 0 < 2)
  have hl := triple_lifts he₁ c
  have hp : lift (adv b p) c % 2 = 0 := by omega
  obtain ⟨hp₁, hp₂⟩ := adv_even hp
  obtain ⟨hq₁, hq₂⟩ := adv_even hq
  have he₂ : (adv c (adv b p)).1 = (adv c (adv b q)).1 + 1 := by omega
  have h₂ : (adv c (adv b p)).2 = 3 * (adv c (adv b q)).2 + 1 := by omega
  obtain ⟨d, hd', ht⟩ := choose_parity (adv c (adv b q)) (by decide : 1 < 2)
  have hl' := triple_lifts he₂ d
  have hs : lift (adv c (adv b p)) d % 2 = 0 := by omega
  obtain ⟨hs₁, hs₂⟩ := adv_even hs
  obtain ⟨ht₁, ht₂⟩ := adv_odd ht
  refine .bit hb (.bit hc (.bit hd' (.done ?_)))
  exact Prod.ext (by omega) (by omega)

private theorem small_gap {p q : Pt} (he : p.1 = q.1) (hd : Nat.dist p.2 q.2 ≤ 1) :
    ∃ n ≤ 3, Meet p q n := by
  unfold Nat.dist at hd
  by_cases h : p.2 = q.2
  · exact ⟨0, by decide, .done (Prod.ext he h)⟩
  by_cases h' : p.2 = q.2 + 1
  · exact ⟨3, le_rfl, adjacent he h'⟩
  · exact ⟨3, le_rfl, (adjacent he.symm (by omega)).swap⟩

private theorem even_gap {p q : Pt} (he : p.1 = q.1) (hd : p.2 % 2 = q.2 % 2) :
    ∃ b < 2, (adv b p).1 = (adv b q).1 ∧
      6 * Nat.dist (adv b p).2 (adv b q).2 ≤ 5 * Nat.dist p.2 q.2 := by
  obtain ⟨b, hb, hp⟩ := choose_parity p (by decide : 0 < 2)
  have hl := equal_lifts he b
  have hq : lift q b % 2 = 0 := by omega
  obtain ⟨hp₁, hp₂⟩ := adv_even hp
  obtain ⟨hq₁, hq₂⟩ := adv_even hq
  refine ⟨b, hb, by omega, ?_⟩
  unfold Nat.dist
  omega

/-- For the orientation with q − p congruent to one modulo four, reverse the two
parities on the next bit. The resulting signed difference is (3(q − p) + 1)/4. -/
private theorem odd_gap {p q : Pt} (he : p.1 = q.1)
    (hd : 1 < Nat.dist p.2 q.2) (hm : q.2 % 4 = (p.2 + 1) % 4) :
    ∃ b < 2, ∃ c < 2, (adv c (adv b p)).1 = (adv c (adv b q)).1 ∧
      6 * Nat.dist (adv c (adv b p)).2 (adv c (adv b q)).2 ≤ 5 * Nat.dist p.2 q.2 := by
  obtain ⟨b, hb, he₁, hd₁⟩ := split_parities he (by omega)
  obtain ⟨c, hc, hp⟩ := choose_parity (adv b p) (by decide : 0 < 2)
  have hl := triple_lifts he₁ c
  have hq : lift (adv b q) c % 2 = 1 := by omega
  obtain ⟨hp₁, hp₂⟩ := adv_even hp
  obtain ⟨hq₁, hq₂⟩ := adv_odd hq
  refine ⟨b, hb, c, hc, by omega, ?_⟩
  unfold Nat.dist at hd ⊢
  omega

private theorem smaller {k d e : ℕ} (h : d * 5 ^ (k + 1) ≤ 6 ^ (k + 1))
    (hde : 6 * e ≤ 5 * d) : e * 5 ^ k ≤ 6 ^ k := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  calc
    6 * (e * 5 ^ k) = (6 * e) * 5 ^ k := (mul_assoc ..).symm
    _ ≤ (5 * d) * 5 ^ k := Nat.mul_le_mul_right _ hde
    _ = d * 5 ^ (k + 1) := by rw [pow_succ]; ac_rfl
    _ ≤ 6 ^ (k + 1) := h
    _ = 6 * 6 ^ k := pow_succ' _ _

private theorem bounded_meet (k : ℕ) {p q : Pt} (he : p.1 = q.1)
    (hd : Nat.dist p.2 q.2 * 5 ^ k ≤ 6 ^ k) : ∃ n ≤ 2 * k + 3, Meet p q n := by
  induction k generalizing p q with
  | zero =>
    simp only [pow_zero, mul_one] at hd
    exact small_gap he hd
  | succ k ih =>
    by_cases h : Nat.dist p.2 q.2 ≤ 1
    · obtain ⟨n, hn, ht⟩ := small_gap he h
      exact ⟨n, by omega, ht⟩
    by_cases hpar : p.2 % 2 = q.2 % 2
    · obtain ⟨b, hb, he', hd'⟩ := even_gap he hpar
      obtain ⟨n, hn, ht⟩ := ih he' (smaller hd hd')
      exact ⟨n + 1, by omega, .bit hb ht⟩
    by_cases hm : q.2 % 4 = (p.2 + 1) % 4
    · obtain ⟨b, hb, c, hc, he', hd'⟩ := odd_gap he (by omega) hm
      obtain ⟨n, hn, ht⟩ := ih he' (smaller hd hd')
      exact ⟨n + 2, by omega, .bit hb (.bit hc ht)⟩
    have hm' : p.2 % 4 = (q.2 + 1) % 4 := by omega
    rw [Nat.dist_comm] at hd h
    obtain ⟨b, hb, c, hc, he', hd'⟩ := odd_gap he.symm (by omega) hm'
    obtain ⟨n, hn, ht⟩ := ih he' (smaller hd hd')
    exact ⟨n + 2, by omega, (Meet.bit hb (.bit hc ht)).swap⟩

private theorem four_rounds {d k : ℕ} (hd : d ≤ 2 ^ k) :
    d * 5 ^ (4 * k) ≤ 6 ^ (4 * k) := by
  calc
    _ ≤ 2 ^ k * 5 ^ (4 * k) := Nat.mul_le_mul_right _ hd
    _ = (2 * 5 ^ 4) ^ k := by rw [pow_mul, mul_pow]
    _ ≤ (6 ^ 4) ^ k := Nat.pow_le_pow_left (by decide : 2 * 5 ^ 4 ≤ 6 ^ 4) k
    _ = 6 ^ (4 * k) := (pow_mul _ _ _).symm

/-- Two particles with equal odd counts and bounded intercept gap can be merged
by a common binary continuation of at most 8192 bits. -/
theorem clear_tie {A : SetP} {p q : Pt} (hp : p ∈ A) (hq : q ∈ A)
    (he : p.1 = q.1) (hne : p ≠ q) (hd : Nat.dist p.2 q.2 ≤ 2 ^ 440) (a : ℝ) :
    ∃ (B : SetP) (z : ℝ) (n : ℕ), n ≤ 2 ^ 13 ∧ Flight A a n B z ∧ B.card < A.card := by
  obtain ⟨n, hn, ht⟩ := bounded_meet (4 * 440) he (four_rounds hd)
  obtain ⟨B, z, i, hi, hf, hc⟩ := ht.execute hp hq hne a
  exact ⟨B, z, i, hi.trans (hn.trans (by decide)), hf, hc⟩

end Fuse
