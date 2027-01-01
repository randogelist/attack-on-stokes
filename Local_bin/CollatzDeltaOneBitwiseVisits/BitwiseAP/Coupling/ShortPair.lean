-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
-- Local change for Lean 4.33. Compare the two summands directly in ordered_pair.
module

public import BitwiseAP.Coupling.Parameters
import all BitwiseAP.Coupling.Extremes
import all BitwiseAP.Coupling.Ties

/-!
# Merging particles from a common count bin

For a positive gap, reserve the full allowance for every smaller gap and
only the current holding credit plus one for this gap. A common parity
can decrease the credit, and opposite parities allow a smaller gap.
At equal counts the real translation cancels from the state difference.
-/

@[expose] public section

namespace BitwiseAP.Fuse.Linear

open Finset Steering

private def reserve (h : ℕ → ℤ → ℕ) : ℕ → Pt → Pt → ℕ
  | 0, _, _ => 0
  | g + 1, p, q =>
    (∑ i ∈ range g, (fee (i + 1) + 1)) + 1 + h (g + 1) (offset (g + 1) p q)

private theorem reserve_le {h : ℕ → ℤ → ℕ} (hh : Holding h) (g : ℕ) (p q : Pt) :
    reserve h g p q ≤ ∑ i ∈ range g, (fee (i + 1) + 1) := by
  cases g with
  | zero => simp [reserve]
  | succ g =>
    rw [reserve, sum_range_succ]
    have := hh.bound (k := g + 1) (by omega) (offset (g + 1) p q)
    omega

/-- At a common parity the gap is unchanged. The two possible credits
sum to twice the old one minus two. -/
private theorem credits {h : ℕ → ℤ → ℕ} (hh : Holding h)
    {g : ℕ} {p q : Pt} (hg : 0 < g) (he : q.1 = p.1 + g)
    (hc : lift p 0 % 2 = lift q 0 % 2) :
    h g (offset g (adv 0 p) (adv 0 q)) + h g (offset g (adv 1 p) (adv 1 q)) + 2 =
      2 * h g (offset g p q) := by
  have cp := adv_complement p
  have cq := adv_complement q
  by_cases hs : lift p 0 % 2 = 0
  · apply hh.mean hg
    · simpa using offset_step he hs (show lift q 0 % 2 = 0 by omega)
    · simpa using offset_step he (show lift p 1 % 2 = 1 by omega)
        (show lift q 1 % 2 = 1 by omega)
  · rw [Nat.add_comm (h g (offset g (adv 0 p) (adv 0 q)))]
    apply hh.mean hg
    · simpa using offset_step he (show lift p 1 % 2 = 0 by omega)
        (show lift q 1 % 2 = 0 by omega)
    · simpa using offset_step he (show lift p 0 % 2 = 1 by omega)
        (show lift q 0 % 2 = 1 by omega)

private theorem decrease {h : ℕ → ℤ → ℕ} (hh : Holding h)
    {g : ℕ} {p q : Pt} (hg : 0 < g) (he : q.1 = p.1 + g) :
    ∃ b < 2, ∃ j : ℕ, (adv b q).1 = (adv b p).1 + j ∧
      reserve h j (adv b p) (adv b q) < reserve h g p q := by
  cases g with
  | zero => omega
  | succ g =>
    have cp := adv_complement p
    have cq := adv_complement q
    by_cases hc : lift p 0 % 2 = lift q 0 % 2
    · have hm := credits hh hg he hc
      by_cases h0 : h (g + 1) (offset (g + 1) (adv 0 p) (adv 0 q)) <
          h (g + 1) (offset (g + 1) p q)
      · refine ⟨0, by decide, g + 1, ?_, ?_⟩
        · rw [adv_level, adv_level]
          omega
        · simp only [reserve]
          omega
      · refine ⟨1, by decide, g + 1, ?_, ?_⟩
        · rw [adv_level, adv_level]
          omega
        · simp only [reserve]
          omega
    · obtain ⟨b, hb, hp⟩ := choose_parity p (by decide : 1 < 2)
      have hq : lift q b % 2 = 0 := by
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> omega
      refine ⟨b, hb, g, ?_, ?_⟩
      · rw [adv_level, adv_level]
        omega
      · apply lt_of_le_of_lt (reserve_le hh g (adv b p) (adv b q))
        rw [reserve]
        omega

private theorem growth {x : ℝ} {p : Pt} {e : ℕ} (hp : 0 ≤ v x p)
    (hu : v x p + 1 ≤ 2 ^ e) (b : ℕ) :
    0 ≤ v (root x b) (adv b p) ∧ v (root x b) (adv b p) + 1 ≤ 2 ^ (e + 1) := by
  rw [adv_v, pow_succ]
  rcases (show lift p b % 2 = 0 ∨ lift p b % 2 = 1 by omega) with h | h
  · rw [h, Nat.cast_zero, pow_zero]
    constructor <;> linarith
  · rw [h, Nat.cast_one, pow_one]
    constructor <;> linarith

private theorem tie_distance {x : ℝ} {p q : Pt} {e : ℕ} (he : q.1 = p.1)
    (hp : 0 ≤ v x p) (hp' : v x p + 1 ≤ 2 ^ e)
    (hq : 0 ≤ v x q) (hq' : v x q + 1 ≤ 2 ^ e) :
    Nat.dist p.2 q.2 ≤ 2 ^ e := by
  unfold v at hp hp' hq hq'
  rw [he] at hq hq'
  have hl : (p.2 : ℝ) ≤ (q.2 : ℝ) + 2 ^ e := by linarith only [hp', hq]
  have hr : (q.2 : ℝ) ≤ (p.2 : ℝ) + 2 ^ e := by linarith only [hq', hp]
  have hl' : p.2 ≤ q.2 + 2 ^ e := by exact_mod_cast hl
  have hr' : q.2 ≤ p.2 + 2 ^ e := by exact_mod_cast hr
  unfold Nat.dist
  omega

/-- Each step spends one unit of reserve and permits one extra bit of state size. -/
private theorem align {h : ℕ → ℤ → ℕ} (hh : Holding h) (a t : ℕ)
    {g e : ℕ} {x : ℝ} {p q : Pt} (he : q.1 = p.1 + g)
    (ht : reserve h g p q ≤ t) (hsize : e + t ≤ 9 * a)
    (hp : 0 ≤ v x p) (hp' : v x p + 1 ≤ 2 ^ e)
    (hq : 0 ≤ v x q) (hq' : v x q + 1 ≤ 2 ^ e) :
    ∃ n ≤ t + 2 * (4 * (9 * a)) + 3, Meet p q n := by
  induction t using Nat.strong_induction_on generalizing g e x p q with
  | h t ih =>
    by_cases hz : g = 0
    · have hd := tie_distance (show q.1 = p.1 by omega) hp hp' hq hq'
      have hd' : Nat.dist p.2 q.2 ≤ 2 ^ (9 * a) :=
        hd.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      obtain ⟨n, hn, hm⟩ := bounded_meet (4 * (9 * a)) (show p.1 = q.1 by omega)
        (four_rounds hd')
      exact ⟨n, by omega, hm⟩
    obtain ⟨b, hb, j, he', hlt⟩ := decrease hh (Nat.pos_of_ne_zero hz) he
    obtain ⟨hl, hu⟩ := growth hp hp' b
    obtain ⟨hl', hu'⟩ := growth hq hq' b
    obtain ⟨n, hn, hm⟩ := ih (t - 1) (by omega) (e := e + 1) he'
      (by omega) (by omega) hl hu hl' hu'
    exact ⟨n + 1, by omega, .bit hb hm⟩

/-- Pad an early merger with zero bits. Bits are read least significant first. -/
private theorem pad_walk {p q : Pt} {n m : ℕ} (h : Meet p q n) (hm : n ≤ m) :
    ∃ r : ℕ, r < 2 ^ m ∧ walk m r p = walk m r q := by
  induction h generalizing m with
  | done he => exact ⟨0, by positivity, by rw [he]⟩
  | @bit p q b n hb _ ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨r, hr, hw⟩ := ih (Nat.le_of_succ_le_succ hm)
      refine ⟨2 * r + b, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · have hbit : (2 * r + b) % 2 = b := by omega
        have htail : (2 * r + b) / 2 = r := by omega
        simpa only [walk, hbit, htail] using hw

private theorem ordered_pair {h : ℕ → ℤ → ℕ} (hh : Holding h)
    (hs : ∀ k : ℕ, ∑ i ∈ range k, (fee (i + 1) + 1) ≤ 6 * k)
    {a : ℕ} (ha : 0 < a) {x : ℝ} {p q : Pt} (hle : p.1 ≤ q.1)
    (hbin : p.1 / a = q.1 / a)
    (hp : 0 ≤ v x p) (hp' : v x p ≤ 2 ^ (2 * a))
    (hq : 0 ≤ v x q) (hq' : v x q ≤ 2 ^ (2 * a)) : Can a p q := by
  have hgap : q.1 - p.1 ≤ a := by
    have hl := Nat.mod_add_div p.1 a
    have hr := Nat.mod_add_div q.1 a
    rw [hbin] at hl
    have := Nat.mod_lt q.1 ha
    omega
  have ht := (reserve_le hh (q.1 - p.1) p q).trans (hs _)
  have h1 : (1 : ℝ) ≤ 2 ^ (2 * a) := one_le_pow₀ (by norm_num)
  have hpl : v x p + 1 ≤ 2 ^ (2 * a + 1) := by
    rw [pow_succ, mul_two]
    exact add_le_add hp' h1
  have hql : v x q + 1 ≤ 2 ^ (2 * a + 1) := by
    rw [pow_succ, mul_two]
    exact add_le_add hq' h1
  obtain ⟨n, hn, hm⟩ := align hh a (6 * (q.1 - p.1)) (g := q.1 - p.1)
    (e := 2 * a + 1) (show q.1 = p.1 + (q.1 - p.1) by omega) ht
    (by omega) hp hpl hq hql
  exact pad_walk hm (by omega : n ≤ 128 * a)

/-- Two bounded particles in one count bin have an exact-length common merger. -/
theorem short_pairs {h : ℕ → ℤ → ℕ} (hh : Holding h)
    (hs : ∀ k : ℕ, ∑ i ∈ Finset.range k, (fee (i + 1) + 1) ≤ 6 * k) : PairBound := by
  intro a ha x p q hbin hp hp' hq hq'
  rcases le_total p.1 q.1 with hl | hr
  · exact ordered_pair hh hs ha hl hbin hp hp' hq hq'
  · obtain ⟨r, hr', hw⟩ := ordered_pair hh hs ha hr hbin.symm hq hq' hp hp'
    exact ⟨r, hr', hw.symm⟩

end BitwiseAP.Fuse.Linear

end
