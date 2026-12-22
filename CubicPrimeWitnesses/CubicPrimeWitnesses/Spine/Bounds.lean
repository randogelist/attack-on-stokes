import CubicPrimeWitnesses.Spine.Roots

/-!
Prime product estimate for the sixth-power LCM bound. All sizes and
calculation steps are in the natural numbers.
-/

set_option autoImplicit false

namespace CubicPrimeWitnesses
open Finset

/-- Distinct positive primes in the class 1 mod 6 use at least six places
per prime. Their product dominates the factorial of their number. -/
private theorem support_bounds (s : Finset ℕ) (B : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p % 6 = 1 ∧ p ≤ B) :
    6 * s.card ≤ B ∧ Nat.factorial s.card ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max generalizing B with
  | empty => simp
  | insert p s hmax ih =>
    have hnot : p ∉ s := fun hp => (lt_irrefl p) (hmax p hp)
    obtain ⟨hp, hmod, hpb⟩ := hs p (mem_insert_self p s)
    have h2 := hp.two_le
    have h7 : 7 ≤ p := by omega
    have hs' : ∀ q ∈ s, Nat.Prime q ∧ q % 6 = 1 ∧ q ≤ p - 6 := by
      intro q hq
      obtain ⟨hqP, hqm, _⟩ := hs q (mem_insert_of_mem hq)
      have hlt := hmax q hq
      exact ⟨hqP, hqm, by omega⟩
    obtain ⟨hc, hf⟩ := ih (p - 6) hs'
    rw [card_insert_of_notMem hnot, prod_insert hnot, Nat.factorial_succ]
    exact ⟨by omega, Nat.mul_le_mul (by omega) hf⟩

private theorem factorial_bound (s : Finset ℕ) (B : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p % 6 = 1 ∧ p ≤ B)
    (hf : Nat.factorial s.card ≤ ∏ p ∈ s, p) :
    Nat.factorial s.card ≤ 4 ^ B := by
  have hsub : s ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h, _, hB⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
  apply hf.trans
  refine le_trans ?_ (primorial_le_four_pow B)
  unfold primorial
  refine Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _) ?_
  intro p hp _
  exact (mem_filter.mp hp).2.pos

private theorem cardinal_power_bound (B k : ℕ) (hf : Nat.factorial k ≤ 4 ^ B) :
    B ^ k ≤ 2 ^ (3*B+k) := by
  calc
    B ^ k ≤ (B+1)^k := Nat.pow_le_pow_left (Nat.le_succ B) k
    _ ≤ (B+1).ascFactorial k := Nat.pow_succ_le_ascFactorial (B+1) k
    _ = Nat.factorial k * Nat.choose (B+k) k :=
      Nat.ascFactorial_eq_factorial_mul_choose B k
    _ ≤ 4^B * 2^(B+k) := Nat.mul_le_mul hf (Nat.choose_le_two_pow (B+k) k)
    _ = 2^(3*B+k) := by
      rw [show (4 : ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_add,
        show 2*B+(B+k) = 3*B+k by omega]

private theorem value_bound (B : ℕ) (hB : 1 ≤ B) :
    F (64 * B) ≤ 2^43 * B^6 := by
  have hpow : 1 ≤ B^6 := Nat.one_le_pow 6 B hB
  unfold F
  rw [mul_pow]
  calc
    1 + 108*(64^6 * B^6) ≤ B^6 + 108*(64^6 * B^6) := Nat.add_le_add_right hpow _
    _ = (1 + 108*64^6) * B^6 := by rw [add_mul, one_mul, mul_assoc]
    _ ≤ 2^43 * B^6 := Nat.mul_le_mul_right _ (by norm_num)

private theorem small_product_bound (B : ℕ) (hB : 1 ≤ B)
    (s : Finset ℕ) (H : ℕ → ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p % 6 = 1 ∧ p ≤ B)
    (hX : ∀ p ∈ s, H p ≤ F (64*B)) :
    (∏ p ∈ s, H p)^6 ≤ 2 ^ (157 * B) := by
  obtain ⟨hc, hf⟩ := support_bounds s B hs
  have hk := cardinal_power_bound B s.card (factorial_bound s B hs hf)
  have hprod : (∏ p ∈ s, H p) ≤ 2 ^ (43*s.card + (3*B+s.card)*6) := by
    calc
      (∏ p ∈ s, H p) ≤ ∏ _p ∈ s, (2^43 * B^6) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p hp => (hX p hp).trans (value_bound B hB))
      _ = (2^43)^s.card * (B^s.card)^6 := by
        rw [prod_const, mul_pow, ← pow_mul B 6 s.card,
          Nat.mul_comm 6 s.card, pow_mul B s.card 6]
      _ ≤ (2^43)^s.card * (2^(3*B+s.card))^6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 6)
      _ = 2 ^ (43*s.card + (3*B+s.card)*6) := by
        rw [pow_add (2 : ℕ) (43*s.card) ((3*B+s.card)*6),
          pow_mul (2 : ℕ) 43 s.card, pow_mul (2 : ℕ) (3*B+s.card) 6]
  apply (Nat.pow_le_pow_left hprod 6).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem large_product_bound (B : ℕ) (hB : 1 ≤ B)
    (s : Finset ℕ) (H : ℕ → ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p % 6 = 1 ∧ B < p)
    (hX : ∀ p ∈ s, H p ≤ F (64*B)) :
    (∏ p ∈ s, H p) ≤ (∏ p ∈ s, p)^22 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro p hp
  obtain ⟨hpr, hmod, hlt⟩ := hs p hp
  have h2 := hpr.two_le
  have h7 : 7 ≤ p := by omega
  calc
    H p ≤ 2^43 * B^6 := (hX p hp).trans (value_bound B hB)
    _ ≤ p^16 * p^6 := Nat.mul_le_mul
      (le_trans (by norm_num : (2 : ℕ)^43 ≤ 7^16) (Nat.pow_le_pow_left h7 16))
      (Nat.pow_le_pow_left hlt.le 6)
    _ = p^22 := (pow_add p 16 6).symm

/-- Under the claimed upper bound on the large prime product, even all
the small prime factors together leave an exponent deficit. -/
private theorem impossible_bound (B : ℕ) (hB : 1 ≤ B) :
    ¬ 108^(64*B) ≤ ((4^B)^22)^6 * 2^(157*B) := by
  have hlo : (2 : ℕ)^(432*B) ≤ 108^(64*B) := by
    calc
      (2 : ℕ)^(432*B) = (2^27)^(16*B) := by
        rw [← pow_mul, show 27*(16*B) = 432*B by omega]
      _ ≤ (108^4)^(16*B) := Nat.pow_le_pow_left (by norm_num) _
      _ = 108^(64*B) := by rw [← pow_mul, show 4*(16*B) = 64*B by omega]
  have heq : (((4 : ℕ)^B)^22)^6 * 2^(157*B) = 2^(421*B) := by
    rw [show (4 : ℕ) = 2^2 by norm_num, ← pow_mul (2 : ℕ) 2 B,
      ← pow_mul (2 : ℕ) (2*B) 22, ← pow_mul (2 : ℕ) (2*B*22) 6,
      ← pow_add, show 2*B*22*6 + 157*B = 421*B by omega]
  rw [heq]
  exact not_le.mpr ((Nat.pow_lt_pow_right (by norm_num : (1 : ℕ) < 2)
    (by omega : 421 * B < 432 * B)).trans_le hlo)

theorem product_bound (B : ℕ) (hB : 1 ≤ B) (s : Finset ℕ) (H : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p % 6 = 1)
    (hX : ∀ p ∈ s, H p ≤ F (64*B))
    (hL : 108^(64*B) ≤ (∏ p ∈ s, H p)^6) :
    4^B < ∏ p ∈ s.filter (fun p => B < p), p := by
  let t := s.filter (fun p => B < p)
  let u := s.filter (fun p => ¬ B < p)
  have ht : ∀ p ∈ t, Nat.Prime p ∧ p % 6 = 1 ∧ B < p := by
    intro p hp
    obtain ⟨hps, hlt⟩ := mem_filter.mp hp
    exact ⟨(hs p hps).1, (hs p hps).2, hlt⟩
  have hu : ∀ p ∈ u, Nat.Prime p ∧ p % 6 = 1 ∧ p ≤ B := by
    intro p hp
    obtain ⟨hps, hle⟩ := mem_filter.mp hp
    exact ⟨(hs p hps).1, (hs p hps).2, le_of_not_gt hle⟩
  have hlarge := large_product_bound B hB t H ht
    (fun p hp => hX p (mem_filter.mp hp).1)
  have hsmall := small_product_bound B hB u H hu
    (fun p hp => hX p (mem_filter.mp hp).1)
  have heq : (∏ p ∈ s, H p) = (∏ p ∈ t, H p) * ∏ p ∈ u, H p :=
    (Finset.prod_filter_mul_prod_filter_not s (fun p => B < p) H).symm
  by_contra hn
  have hP : (∏ p ∈ t, p) ≤ 4^B := le_of_not_gt hn
  apply impossible_bound B hB
  apply hL.trans
  rw [heq, mul_pow]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_left (hlarge.trans (Nat.pow_le_pow_left hP 22)) 6) hsmall

end CubicPrimeWitnesses
