import Mathlib

/-!
# Ordered prime marks and the finite square in (113)–(114)

The order argument works for any finite set of natural numbers. In (113)
the set consists of distinct allowed primes, so a subset encodes a
squarefree divisor and the parity of its cardinality gives the Möbius sign.
-/

noncomputable section

open scoped BigOperators

namespace MasterPackage.HardyLittlewood.RoughFourth

def upperOn (s : Finset ℕ) (H : ℕ → ℕ → ℝ) : ℝ :=
  1 - (s.card : ℝ) + ∑ p ∈ s, ∑ q ∈ s.filter (· < p), H q p

def lowerOn (s : Finset ℕ) (D : ℕ → ℝ) : ℝ :=
  1 - ∑ p ∈ s, D p

def mobiusSquare (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * f (∏ p ∈ t, p)) ^ 2

@[simp] theorem upperOn_empty (H : ℕ → ℕ → ℝ) : upperOn ∅ H = 1 := by
  simp [upperOn]

@[simp] theorem lowerOn_empty (D : ℕ → ℝ) : lowerOn ∅ D = 1 := by
  simp [lowerOn]

@[simp] theorem mobiusSquare_empty (f : ℕ → ℝ) :
    mobiusSquare ∅ f = f 1 ^ 2 := by
  simp [mobiusSquare]

theorem mobiusSquare_nonneg (s : Finset ℕ) (f : ℕ → ℝ) :
    0 ≤ mobiusSquare s f := by
  unfold mobiusSquare
  exact sq_nonneg _

theorem mobiusSquare_plateau {s : Finset ℕ} {f : ℕ → ℝ}
    (hs : s.Nonempty) (hf : ∀ t ∈ s.powerset, f (∏ p ∈ t, p) = 1) :
    mobiusSquare s f = 0 := by
  have hzero : (∏ _p ∈ s, ((-1 : ℝ) + 1)) = 0 := by
    obtain ⟨p, hp⟩ := hs
    exact Finset.prod_eq_zero hp (by norm_num)
  rw [Finset.prod_add] at hzero
  have halt : (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = 0 := by
    simpa [Finset.prod_const] using hzero
  have hsum : (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * f (∏ p ∈ t, p)) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    rw [hf t ht, mul_one]
  unfold mobiusSquare
  rw [hsum, halt]
  norm_num

private theorem below_min_empty {s : Finset ℕ} {q : ℕ}
    (hmin : ∀ p ∈ s, q ≤ p) : s.filter (· < q) = ∅ := by
  ext p
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
  exact fun hp => (not_lt_of_ge (hmin p hp.1)) hp.2

theorem mobiusSquare_below_min {s : Finset ℕ} {q : ℕ} {f : ℕ → ℝ}
    (hmin : ∀ p ∈ s, q ≤ p) (hf : f 1 = 1) :
    mobiusSquare (s.filter (· < q)) f = 1 := by
  rw [below_min_empty hmin, mobiusSquare_empty, hf, one_pow]

/-! Erasing the least mark exhibits the exact surviving sums of (118). -/

theorem upperOn_eq_erase {s : Finset ℕ} {H : ℕ → ℕ → ℝ} {q : ℕ}
    (hq : q ∈ s) (hmin : ∀ p ∈ s, q ≤ p)
    (hone : ∀ p ∈ s, q < p → H q p = 1) :
    upperOn s H =
      ∑ p ∈ s.erase q, ∑ r ∈ (s.erase q).filter (· < p), H r p := by
  let t := s.erase q
  have hqt : q ∉ t := by simp [t]
  have hs : insert q t = s := Finset.insert_erase hq
  have hsmall : (insert q t).filter (· < q) = ∅ := by
    rw [hs]
    exact below_min_empty hmin
  have hpair : ∀ p ∈ t, (∑ r ∈ (insert q t).filter (· < p), H r p) =
      1 + ∑ r ∈ t.filter (· < p), H r p := by
    intro p hp
    obtain ⟨hne, hps⟩ := Finset.mem_erase.mp hp
    have hqp : q < p := lt_of_le_of_ne (hmin p hps) (Ne.symm hne)
    have hf : (insert q t).filter (· < p) = insert q (t.filter (· < p)) := by
      rw [Finset.filter_insert, if_pos hqp]
    have hn : q ∉ t.filter (· < p) := fun h => hqt (Finset.mem_filter.mp h).1
    rw [hf, Finset.sum_insert hn, hone p hps hqp]
  calc
    upperOn s H = upperOn (insert q t) H := congrArg (fun a => upperOn a H) hs.symm
    _ = ∑ p ∈ t, ∑ r ∈ t.filter (· < p), H r p := by
      unfold upperOn
      rw [Finset.card_insert_of_notMem hqt, Finset.sum_insert hqt, hsmall,
        Finset.sum_empty, zero_add, Finset.sum_congr rfl hpair, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      ring

theorem lowerOn_eq_erase {s : Finset ℕ} {D : ℕ → ℝ} {q : ℕ}
    (hq : q ∈ s) (hone : D q = 1) :
    lowerOn s D = -(∑ p ∈ s.erase q, D p) := by
  unfold lowerOn
  rw [← Finset.add_sum_erase s D hq, hone]
  ring

theorem upperOn_nonneg {s : Finset ℕ} {H : ℕ → ℕ → ℝ}
    (hH : ∀ q ∈ s, ∀ p ∈ s, q < p → 0 ≤ H q p)
    (hmin : ∀ q ∈ s, (∀ l ∈ s, q ≤ l) → ∀ p ∈ s, q < p → H q p = 1) :
    0 ≤ upperOn s H := by
  by_cases hs : s.Nonempty
  · have hq := s.min'_mem hs
    have hle : ∀ l ∈ s, s.min' hs ≤ l := fun l hl => s.min'_le l hl
    rw [upperOn_eq_erase hq hle (hmin _ hq hle)]
    refine Finset.sum_nonneg ?_
    intro p hp
    refine Finset.sum_nonneg ?_
    intro r hr
    obtain ⟨hrt, hrp⟩ := Finset.mem_filter.mp hr
    exact hH r (Finset.mem_erase.mp hrt).2 p (Finset.mem_erase.mp hp).2 hrp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, upperOn_empty]
    exact zero_le_one

theorem lowerOn_nonpos {s : Finset ℕ} {D : ℕ → ℝ} (hs : s.Nonempty)
    (hD : ∀ p ∈ s, 0 ≤ D p)
    (hmin : ∀ q ∈ s, (∀ l ∈ s, q ≤ l) → D q = 1) :
    lowerOn s D ≤ 0 := by
  have hq := s.min'_mem hs
  have hle : ∀ l ∈ s, s.min' hs ≤ l := fun l hl => s.min'_le l hl
  rw [lowerOn_eq_erase hq (hmin _ hq hle)]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun p hp => hD p (Finset.mem_erase.mp hp).2)

/-- In the two-mark rule, the exceptional branch is exactly one. -/
theorem upperOn_nonneg_of_squares {s : Finset ℕ} {H : ℕ → ℕ → ℝ}
    (h : ∀ q ∈ s, ∀ p ∈ s, q < p →
      H q p = 1 ∨ ∃ f : ℕ → ℝ, f 1 = 1 ∧ H q p = mobiusSquare (s.filter (· < q)) f) :
    0 ≤ upperOn s H := by
  apply upperOn_nonneg
  · intro q hq p hp hqp
    rcases h q hq p hp hqp with h1 | ⟨f, _, hf⟩
    · rw [h1]
      exact zero_le_one
    · rw [hf]
      exact mobiusSquare_nonneg _ _
  · intro q hq hmin p hp hqp
    rcases h q hq p hp hqp with h1 | ⟨f, hf, heq⟩
    · exact h1
    · exact heq.trans (mobiusSquare_below_min hmin hf)

theorem lowerOn_nonpos_of_squares {s : Finset ℕ} {D : ℕ → ℝ}
    (hs : s.Nonempty)
    (h : ∀ p ∈ s, ∃ f : ℕ → ℝ, f 1 = 1 ∧ D p = mobiusSquare (s.filter (· < p)) f) :
    lowerOn s D ≤ 0 := by
  apply lowerOn_nonpos hs
  · intro p hp
    obtain ⟨f, _, heq⟩ := h p hp
    rw [heq]
    exact mobiusSquare_nonneg _ _
  · intro p hp hmin
    obtain ⟨f, hf, heq⟩ := h p hp
    exact heq.trans (mobiusSquare_below_min hmin hf)

theorem upperOn_eq_zero_of_card_le_two {s : Finset ℕ} {H : ℕ → ℕ → ℝ}
    (hs : s.Nonempty) (hcard : s.card ≤ 2)
    (hmin : ∀ q ∈ s, (∀ l ∈ s, q ≤ l) → ∀ p ∈ s, q < p → H q p = 1) :
    upperOn s H = 0 := by
  have hq := s.min'_mem hs
  have hle : ∀ l ∈ s, s.min' hs ≤ l := fun l hl => s.min'_le l hl
  rw [upperOn_eq_erase hq hle (hmin _ hq hle)]
  refine Finset.sum_eq_zero ?_
  intro p hp
  refine Finset.sum_eq_zero ?_
  intro r hr
  obtain ⟨hrt, hrp⟩ := Finset.mem_filter.mp hr
  have hsub : ({r, p} : Finset ℕ) ⊆ s.erase (s.min' hs) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hrt
    · exact hp
  have htwo : ({r, p} : Finset ℕ).card = 2 := by simp [ne_of_lt hrp]
  have hc := Finset.card_le_card hsub
  rw [htwo, Finset.card_erase_of_mem hq] at hc
  omega

end MasterPackage.HardyLittlewood.RoughFourth
