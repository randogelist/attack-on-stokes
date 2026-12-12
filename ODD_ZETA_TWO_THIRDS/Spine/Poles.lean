import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
BX04. Integrality of the finite corrections, grouped by pole.

The identity x y = m (x - y) with m integral forces coprime reduced
denominators. This replaces the argument at individual primes.
-/

namespace OddZetaTwoThirds.Poles

private theorem coprime_den_of_mul_eq {x y : ℚ} {m : ℕ}
    (h : x * y = (m : ℚ) * (x - y)) :
    Nat.Coprime x.den y.den := by
  have hnum : x.num * y.num =
      (m : ℤ) * (x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) := by
    apply Rat.intCast_injective
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
    calc
      _ = x * y * (x.den : ℚ) * (y.den : ℚ) := by ring
      _ = _ := by rw [h]; ring
  let g := Nat.gcd x.den y.den
  have hx : g ∣ x.den := Nat.gcd_dvd_left _ _
  have hy : g ∣ y.den := Nat.gcd_dvd_right _ _
  have hd : g ∣ x.num.natAbs * y.num.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natCast_dvd_natCast, Int.dvd_natAbs, hnum]
    exact dvd_mul_of_dvd_right (dvd_sub
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hy) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx) _)) _
  have hc : Nat.Coprime g (x.num.natAbs * y.num.natAbs) :=
    (x.reduced.symm.of_dvd_left hx).mul_right (y.reduced.symm.of_dvd_left hy)
  exact Nat.eq_one_of_dvd_coprimes hc dvd_rfl hd

/-- Distinct shifts with difference dividing d have coprime reduced
denominators after taking the scaled reciprocals. -/
theorem shifted_den_coprime {t : ℚ} {d k j : ℕ}
    (hkj : k < j) (hd : j - k ∣ d)
    (hk : t + k ≠ 0) (hj : t + j ≠ 0) :
    Nat.Coprime ((d : ℚ) / (t + k)).den ((d : ℚ) / (t + j)).den := by
  obtain ⟨m, hm⟩ := hd
  have hdq : (d : ℚ) = ((j : ℚ) - k) * m := by
    rw [hm, Nat.cast_mul, Nat.cast_sub hkj.le]
  apply coprime_den_of_mul_eq (m := m)
  rw [div_mul_div_comm, div_sub_div _ _ hk hj, ← mul_div_assoc, hdq]
  ring

private theorem coprime_sum_den {m : ℕ} {S : Finset ℕ} {f : ℕ → ℚ}
    (h : ∀ i ∈ S, Nat.Coprime m (f i).den) :
    Nat.Coprime m (∑ i ∈ S, f i).den := by
  revert h
  induction S using Finset.induction_on with
  | empty => intro _; simp [Nat.Coprime]
  | insert i S hi ih =>
      intro h
      rw [Finset.sum_insert hi]
      have h₁ := h i (Finset.mem_insert_self _ _)
      have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      exact (h₁.mul_right h₂).of_dvd_right (Rat.add_den_dvd _ _)

private theorem coprime_pow_den {m : ℕ} {x : ℚ}
    (h : Nat.Coprime m x.den) (i : ℕ) :
    Nat.Coprime m (x ^ i).den := by
  induction i with
  | zero => simp [Nat.Coprime]
  | succ i ih =>
      rw [pow_succ]
      exact (ih.mul_right h).of_dvd_right (Rat.mul_den_dvd _ _)

/-- In a vanishing sum with pairwise coprime reduced denominators, the
denominator of each summand is coprime to that of its own negative. -/
theorem integral_of_sum_zero (S : Finset ℕ) (f : ℕ → ℚ)
    (hpair : ∀ k ∈ S, ∀ j ∈ S, k ≠ j → Nat.Coprime (f k).den (f j).den)
    (hz : (∑ j ∈ S, f j) = 0) {k : ℕ} (hk : k ∈ S) :
    ∃ z : ℤ, f k = (z : ℚ) := by
  have he : (∑ j ∈ S.erase k, f j) = -f k :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add S f hk).trans hz)
  have hc : Nat.Coprime (f k).den (∑ j ∈ S.erase k, f j).den := by
    apply coprime_sum_den
    intro j hj
    obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
    exact hpair k hk j hjS (Ne.symm hne)
  rw [he, Rat.neg_den] at hc
  exact ⟨(f k).num, (Rat.coe_int_num_of_den_eq_one
    (Nat.eq_one_of_dvd_coprimes hc dvd_rfl dvd_rfl)).symm⟩

/-- The first index of a is the pole order, the second is the shift. -/
def correction (d s : ℕ) (a : ℕ → ℕ → ℚ) (t : ℚ) (k : ℕ) : ℚ :=
  (d : ℚ) ^ s * ∑ i ∈ Finset.Icc 1 s, a i k / (t + k) ^ i

private theorem coprime_correction_den {d s k m : ℕ} {a : ℕ → ℕ → ℚ} {t : ℚ}
    (hV : ∀ i ∈ Finset.Icc 1 s, ∃ z : ℤ, (d : ℚ) ^ (s - i) * a i k = (z : ℚ))
    (hm : Nat.Coprime m ((d : ℚ) / (t + k)).den) :
    Nat.Coprime m (correction d s a t k).den := by
  rw [correction, Finset.mul_sum]
  apply coprime_sum_den
  intro i hi
  obtain ⟨z, hz⟩ := hV i hi
  have hs : (d : ℚ) ^ s = (d : ℚ) ^ (s - i) * (d : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).2]
  have he : (d : ℚ) ^ s * (a i k / (t + k) ^ i) =
      (z : ℚ) * ((d : ℚ) / (t + k)) ^ i := by
    rw [hs, ← hz, div_pow]
    ring
  rw [he]
  have hzden : Nat.Coprime m (z : ℚ).den := by simp [Nat.Coprime]
  exact (hzden.mul_right (coprime_pow_den hm i)).of_dvd_right (Rat.mul_den_dvd _ _)

/-- BX04 at a rational zero t of the partial fraction expansion.
For the correction indexed by k and l, take t = l + θ - k.
Only the entire sum over orders at the chosen pole is asserted integral. -/
theorem grouped_correction_integral {n d s : ℕ} {a : ℕ → ℕ → ℚ} {t : ℚ}
    (hd : ∀ u : ℕ, 0 < u → u ≤ n → u ∣ d)
    (ht : ∀ j : ℕ, j ≤ n → t + j ≠ 0)
    (hV : ∀ j ≤ n, ∀ i ∈ Finset.Icc 1 s, ∃ z : ℤ,
      (d : ℚ) ^ (s - i) * a i j = (z : ℚ))
    (hz : (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
      a i j / (t + j) ^ i) = 0)
    {k : ℕ} (hk : k ≤ n) : ∃ z : ℤ, correction d s a t k = (z : ℚ) := by
  refine integral_of_sum_zero (Finset.range (n + 1)) (correction d s a t) ?_ ?_
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · intro j hj l hl hjl
    have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hln := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have hc : Nat.Coprime ((d : ℚ) / (t + j)).den ((d : ℚ) / (t + l)).den := by
      rcases lt_or_gt_of_ne hjl with h | h
      · exact shifted_den_coprime h
          (hd _ (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans hln)) (ht j hjn) (ht l hln)
      · exact (shifted_den_coprime h
          (hd _ (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans hjn)) (ht l hln) (ht j hjn)).symm
    exact coprime_correction_den (hV l hln)
      (coprime_correction_den (hV j hjn) hc.symm).symm
  · unfold correction
    rw [← Finset.mul_sum, hz, mul_zero]

end OddZetaTwoThirds.Poles
