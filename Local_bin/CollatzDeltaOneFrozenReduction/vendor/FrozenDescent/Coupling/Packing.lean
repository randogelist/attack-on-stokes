/- Adapted from Level.Descent.Coupling.Packing by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Particles
public import Mathlib.Data.Nat.Dist

/-!
# Packing particles at a common odd count

When two odd counts agree the real translation cancels. This makes a
bound on the residuals into a bound on the integer separation.
-/

namespace Fuse

open Finset

private theorem same_count_le {p q : Pt} {a : ℝ} {B : ℕ}
    (he : p.1 = q.1) (hp : v a p ≤ (B : ℝ)) (hq : 0 ≤ v a q) :
    p.2 ≤ q.2 + B := by
  unfold v at hp hq
  rw [he] at hp
  have h : (p.2 : ℝ) ≤ (q.2 : ℝ) + (B : ℝ) := by linarith only [hp, hq]
  exact_mod_cast h

private theorem small_card {S : SetP} {a : ℝ} {m : ℕ}
    (hm : ∀ p ∈ S, p.1 ≤ m)
    (hv : ∀ p ∈ S, 0 ≤ v a p ∧ v a p ≤ ((2 ^ 20 : ℕ) : ℝ)) :
    S.card ≤ 2 ^ 21 * (m + 1) := by
  have hc : S.card ≤ ((range (m + 1)) ×ˢ range (2 ^ 21)).card := by
    apply card_le_card_of_injOn (fun p : Pt => (p.1, p.2 % 2 ^ 21))
    · intro p hp
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hm p hp)),
        mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    · intro p hp q hq heq
      change (p.1, p.2 % 2097152) = (q.1, q.2 % 2097152) at heq
      obtain ⟨he, hr⟩ := Prod.mk.inj heq
      have hpq := same_count_le he (hv p hp).2 (hv q hq).1
      have hqp := same_count_le he.symm (hv q hq).2 (hv p hp).1
      change p.2 ≤ q.2 + 1048576 at hpq
      change q.2 ≤ p.2 + 1048576 at hqp
      exact Prod.ext he (by omega)
  rw [card_product, card_range, card_range, Nat.mul_comm] at hc
  exact hc

/-- Large particles pay at least 1024 in mass. The others inject into the
pairs of an odd count and a residue modulo 2^21. -/
public theorem packing {A : SetP} {a : ℝ} (h : Valid A a) {m : ℕ}
    (hm : ∀ p ∈ A, p.1 ≤ m) :
    (A.card : ℝ) ≤ mass A a / 1024 + 2 ^ 21 * (m + 1 : ℕ) := by
  classical
  let S := A.filter (fun p => v a p < 2 ^ 20)
  let L := A.filter (fun p => ¬ v a p < 2 ^ 20)
  have hs : S.card ≤ 2 ^ 21 * (m + 1) := by
    apply small_card (a := a)
    · exact fun p hp => hm p (mem_filter.mp hp).1
    · intro p hp
      obtain ⟨hpA, hps⟩ := mem_filter.mp hp
      refine ⟨h p hpA, ?_⟩
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact hps.le
  have hl : (L.card : ℝ) * 1024 ≤ mass A a := by
    calc
      _ = ∑ _p ∈ L, (1024 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ L, Real.sqrt (v a p) := by
        refine sum_le_sum fun p hp => Real.le_sqrt_of_sq_le ?_
        exact le_trans (by norm_num : (1024 : ℝ) ^ 2 ≤ 2 ^ 20)
          (le_of_not_gt (mem_filter.mp hp).2)
      _ ≤ mass A a := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => Real.sqrt_nonneg (v a p))
  have hc : S.card + L.card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun p => v a p < 2 ^ 20)
  rw [← hc, Nat.cast_add, add_comm]
  exact add_le_add ((le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)).mpr hl)
    (by exact_mod_cast hs)

/-- A mass budget bounds the integer separation of every pair at equal count. -/
public theorem tie_small {A : SetP} {a : ℝ} (h : Valid A a) (hs : mass A a ≤ 2 ^ 220)
    {p q : Pt} (hp : p ∈ A) (hq : q ∈ A) (he : p.1 = q.1) :
    Nat.dist p.2 q.2 ≤ 2 ^ 440 := by
  have hv (r : Pt) (hr : r ∈ A) : v a r ≤ ((2 ^ 440 : ℕ) : ℝ) := by
    have hroot : Real.sqrt (v a r) ≤ mass A a :=
      single_le_sum (f := fun i => Real.sqrt (v a i)) (fun _ _ => Real.sqrt_nonneg _) hr
    have hv' := (Real.sqrt_le_iff.mp (hroot.trans hs)).2
    rw [← pow_mul] at hv'
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hv'
  have hpq := same_count_le he (hv p hp) (h q hq)
  have hqp := same_count_le he.symm (hv q hq) (h p hp)
  unfold Nat.dist
  omega

end Fuse
