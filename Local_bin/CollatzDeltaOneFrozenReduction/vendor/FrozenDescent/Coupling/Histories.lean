/- Adapted from Level.Descent.Coupling.Histories by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Particles
public import Level.FixedTime.Word

/-!
# Physical trajectories of a simultaneous shortcut history

All initial particles read the same low bits.  The affine lift of a particle
retains the unused high bits and the odd count records both physical clocks.
-/

@[expose] public section

namespace Fuse

open Finset CollatzPosDens.Level.FixedTime

private theorem read_bit (p : Pt) (b u : ℕ) :
    lift p (b + 2 * u) % 2 = lift p b % 2 ∧
    2 * lift (adv b p) u =
      3 ^ (lift p b % 2) * lift p (b + 2 * u) + lift p b % 2 := by
  have h : lift p (b + 2 * u) = lift p b + 2 * (3 ^ p.1 * u) := by
    unfold lift
    ring
  rw [h]
  refine ⟨by omega, ?_⟩
  change 2 * ((adv b p).2 + 3 ^ (adv b p).1 * u) = _
  rw [mul_add, adv_state, adv_level, pow_add]
  ring

private theorem physical_step {x y e : ℕ} (hx : 0 < x) (he : x % 2 = e)
    (hy : 2 * y = 3 ^ e * x + e) :
    0 < y ∧ collatz^[1 + e] x = y ∧ collatzAccel^[e] (oddPart x) = oddPart y := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · simp only [pow_zero, one_mul, add_zero] at hy
    have hp : 0 < y := by omega
    refine ⟨hp, ?_, ?_⟩
    · change collatz x = y
      rw [collatz, ite_eq_left he]
      omega
    · change oddPart x = oddPart y
      rw [← hy, oddPart_two_mul hp.ne']
  · rw [pow_one] at hy
    have hp : 0 < y := by omega
    refine ⟨hp, ?_, ?_⟩
    · change collatz (collatz x) = y
      have h : collatz x = 2 * y := by
        rw [collatz, ite_eq_right (by omega)]
        exact hy.symm
      rw [h, collatz, ite_eq_left (by omega)]
      omega
    · change collatzAccel (oddPart x) = oddPart y
      rw [oddPart_of_odd (Nat.odd_iff.mpr he), collatzAccel_eq_oddPart,
        ← hy, oddPart_two_mul hp.ne']

/-- A common low-bit residue realizes the history of every starting particle.
The extra odd count is independent of the unused high bits. -/
theorem Flight.history {A B : SetP} {a z : ℝ} {m : ℕ} (h : Flight A a m B z) :
    ∃ r < 2 ^ m, ∀ p ∈ A, ∃ p' ∈ B, ∃ d : ℕ, p'.1 = p.1 + d ∧ d ≤ m ∧
      ∀ w : ℕ, 0 < lift p (r + 2 ^ m * w) →
        collatz^[m + d] (lift p (r + 2 ^ m * w)) = lift p' w ∧
        collatzAccel^[d] (oddPart (lift p (r + 2 ^ m * w))) = oddPart (lift p' w) := by
  induction h with
  | nil A a =>
    refine ⟨0, by decide, ?_⟩
    intro p hp
    refine ⟨p, hp, 0, rfl, le_rfl, ?_⟩
    intro w _
    simp
  | @cons A B a z b n hb _ ih =>
    obtain ⟨r, hr, ht⟩ := ih
    refine ⟨b + 2 * r, by rw [pow_succ]; omega, ?_⟩
    intro p hp
    obtain ⟨p', hp', d, hd, hd', hw⟩ := ht (adv b p) (mem_push hp b)
    have he : lift p b % 2 ≤ 1 := by omega
    refine ⟨p', hp', d + lift p b % 2, ?_, by omega, ?_⟩
    · rw [hd, adv_level]
      omega
    intro w hx
    have heq : b + 2 * r + 2 ^ (n + 1) * w = b + 2 * (r + 2 ^ n * w) := by ring
    rw [heq] at hx ⊢
    obtain ⟨heven, hstep⟩ := read_bit p b (r + 2 ^ n * w)
    obtain ⟨hy, hc, hs⟩ := physical_step hx heven hstep
    obtain ⟨hC, hS⟩ := hw _ hy
    constructor
    · rw [show n + 1 + (d + lift p b % 2) = n + d + (1 + lift p b % 2) by omega,
        Function.iterate_add_apply, hc, hC]
    · rw [Function.iterate_add_apply, hs, hS]

/-- The simultaneous residue, including the identity of the terminal particle. -/
theorem realize_mem {D m : ℕ} {B : SetP} {z : ℝ}
    (h : Flight (initial D) 0 m B z) (hB : B.card = 1) :
    ∃ r q y : ℕ, r < 2 ^ m ∧ q ≤ m ∧ (q, y) ∈ B ∧
      ∀ i : ℕ, i < D → ∀ w : ℕ, 0 < r + 2 ^ m * w + i →
        collatz^[m + q] (r + 2 ^ m * w + i) = y + 3 ^ q * w ∧
        collatzAccel^[q] (oddPart (r + 2 ^ m * w + i)) = oddPart (y + 3 ^ q * w) := by
  have hD : 0 < D := by
    have hc : B.card ≤ D := h.basic.1.trans (by
      unfold initial
      exact card_image_le.trans (le_of_eq (card_range D)))
    omega
  obtain ⟨⟨q, y⟩, rfl⟩ := card_eq_one.mp hB
  obtain ⟨r, hr, hp⟩ := h.history
  have hs (i : ℕ) (hi : i < D) : (0, i) ∈ initial D :=
    mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  obtain ⟨u, hu, d, he, hd, _⟩ := hp _ (hs 0 hD)
  rw [mem_singleton] at hu
  subst u
  change q = 0 + d at he
  refine ⟨r, q, y, hr, by omega, mem_singleton_self _, ?_⟩
  intro i hi w hw
  obtain ⟨v', hv, d', he', _, hrun⟩ := hp _ (hs i hi)
  rw [mem_singleton] at hv
  subst v'
  change q = 0 + d' at he'
  rw [zero_add] at he'
  subst d'
  have hx : lift (0, i) (r + 2 ^ m * w) = r + 2 ^ m * w + i := by
    simp [lift, add_comm]
  specialize hrun w
  rw [hx] at hrun
  exact hrun hw

/-- Exact joint realization for every positive start on the common cylinder. -/
theorem realize {D m : ℕ} {B : SetP} {z : ℝ}
    (h : Flight (initial D) 0 m B z) (hB : B.card = 1) :
    ∃ r q y : ℕ, r < 2 ^ m ∧ q ≤ m ∧
      ∀ i : ℕ, i < D → ∀ w : ℕ, 0 < r + 2 ^ m * w + i →
        collatz^[m + q] (r + 2 ^ m * w + i) = y + 3 ^ q * w ∧
        collatzAccel^[q] (oddPart (r + 2 ^ m * w + i)) = oddPart (y + 3 ^ q * w) := by
  obtain ⟨r, q, y, hr, hq, _, hw⟩ := realize_mem h hB
  exact ⟨r, q, y, hr, hq, hw⟩

private theorem bound_step {p : Pt} {b k D : ℕ} (hb : b < 2)
    (hl : p.1 ≤ k) (hs : p.2 + 1 ≤ 4 ^ k * (D + 1)) :
    (adv b p).1 ≤ k + 1 ∧ (adv b p).2 + 1 ≤ 4 ^ (k + 1) * (D + 1) := by
  have h3 : 3 ^ p.1 ≤ 4 ^ k * (D + 1) :=
    calc
      _ ≤ 4 ^ p.1 := Nat.pow_le_pow_left (by decide) _
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hl
      _ ≤ 4 ^ k * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hub : 3 ^ p.1 * b ≤ 4 ^ k * (D + 1) := by
    simpa only [mul_one] using (Nat.mul_le_mul h3 (show b ≤ 1 by omega))
  constructor
  · rw [adv_level]
    omega
  · rw [pow_succ', mul_assoc]
    change short (lift p b) + 1 ≤ _
    unfold short lift
    split <;> omega

private theorem trace_aux {A B : SetP} {a z : ℝ} {n : ℕ} (h : Flight A a n B z)
    (D k : ℕ) (hA : ∀ p ∈ A, p.1 ≤ k ∧ p.2 + 1 ≤ 4 ^ k * (D + 1)) :
    ∀ p ∈ B, p.1 ≤ k + n ∧ p.2 + 1 ≤ 4 ^ (k + n) * (D + 1) := by
  induction h generalizing k with
  | nil => exact hA
  | @cons A B a z b n hb _ ih =>
    rw [show k + (n + 1) = k + 1 + n by omega]
    apply ih
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    exact bound_step hb (hA _ hu).1 (hA _ hu).2

/-- Both coordinates of every terminal particle are bounded, even before fusion. -/
theorem trace_bound {D m : ℕ} {B : SetP} {z : ℝ}
    (h : Flight (initial D) 0 m B z) {p : Pt} (hp : p ∈ B) :
    p.1 ≤ m ∧ p.2 + 1 ≤ 4 ^ m * (D + 1) := by
  have hi : ∀ u ∈ initial D, u.1 ≤ 0 ∧ u.2 + 1 ≤ 4 ^ 0 * (D + 1) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    simp only [mem_range] at hi
    simp only [le_refl, pow_zero, one_mul, true_and]
    omega
  simpa only [zero_add] using trace_aux h D 0 hi p hp

private theorem unit_step {p : Pt} {b : ℕ} (hp : 0 < p.1 → ¬ 3 ∣ p.2) :
    0 < (adv b p).1 → ¬ 3 ∣ (adv b p).2 := by
  intro hc
  rw [adv_level] at hc
  have h := adv_state p b
  rcases (show lift p b % 2 = 0 ∨ lift p b % 2 = 1 by omega) with he | he
  · rw [he, pow_zero, one_mul, add_zero] at h
    have hl : 0 < p.1 := by omega
    have hn := hp hl
    have hd : 3 ∣ 3 ^ p.1 * b := dvd_mul_of_dvd_left (dvd_pow_self 3 hl.ne') b
    unfold lift at h
    omega
  · rw [he, pow_one] at h
    omega

private theorem unit_aux {A B : SetP} {a z : ℝ} {n : ℕ} (h : Flight A a n B z)
    (hA : ∀ p ∈ A, 0 < p.1 → ¬ 3 ∣ p.2) : ∀ p ∈ B, 0 < p.1 → ¬ 3 ∣ p.2 := by
  induction h with
  | nil => exact hA
  | @cons A B a z b n hb _ ih =>
    apply ih
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    exact unit_step (hA u hu)

/-- After the first odd transition, the lifted value remains prime to three. -/
theorem trace_unit {D m : ℕ} {B : SetP} {z : ℝ}
    (h : Flight (initial D) 0 m B z) {p : Pt} (hp : p ∈ B) (hq : 0 < p.1) :
    ¬ 3 ∣ p.2 := by
  refine unit_aux h ?_ p hp hq
  intro u hu
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  exact fun e => False.elim (Nat.lt_irrefl 0 e)

/-- Fusion of at least two consecutive inputs forces a positive common odd count. -/
theorem trace_pos {D m : ℕ} {B : SetP} {z : ℝ}
    (h : Flight (initial D) 0 m B z) (hB : B.card = 1) (hD : 2 ≤ D)
    {p : Pt} (hp : p ∈ B) : 1 ≤ p.1 := by
  have hs (i : ℕ) (hi : i < D) : (0, i) ∈ initial D :=
    mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  have heq : B = {p} := (card_eq_one.mp hB).elim fun x hx => by
    rw [hx] at hp ⊢
    rw [mem_singleton] at hp
    rw [hp]
  cases h with
  | nil =>
    have h0 := hs 0 (by omega)
    have h1 := hs 1 (by omega)
    rw [heq, mem_singleton] at h0 h1
    exact False.elim (by have hc := h0.trans h1.symm; simp at hc)
  | @cons A B a z b n hb tail =>
    obtain ⟨_, _, ht⟩ := tail.history
    have hi := hs (1 - b) (by omega)
    obtain ⟨u, hu, d, hd, _, _⟩ := ht _ (mem_push hi b)
    rw [heq, mem_singleton] at hu
    subst u
    rw [hd, adv_level]
    simp only [lift, pow_zero, one_mul]
    omega

end Fuse

end
