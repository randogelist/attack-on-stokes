import FRONTIER_PRIME.Spine.Kummer

/-! A splitting test over a prime field. If the binomial splits, its k distinct
roots have a common power at the remainder of q - 1 modulo k. A positive
remainder would give too many roots for a polynomial of smaller degree. -/

set_option autoImplicit false

namespace FrontierPrime.ES
open Polynomial

theorem binomial_splits {q k : ℕ} (hq : Nat.Prime q) (hk : 1 ≤ k) (hlt : k < q)
    {a : ZMod q} (ha : a ≠ 0) :
    (Polynomial.X ^ k - Polynomial.C a : Polynomial (ZMod q)).Splits ↔
      k ∣ q - 1 ∧ ∃ z : ZMod q, z ^ k = a := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have hk0 : 0 < k := hk
  have nz (x : ZMod q) (hx : x ^ k = a) : x ≠ 0 := by
    intro he
    rw [he, zero_pow hk0.ne'] at hx
    exact ha hx.symm
  constructor
  · intro hs
    have hcard : (nthRoots k a).card = k := by
      rw [nthRoots, ← hs.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
    have hpos : 0 < (nthRoots k a).card := by
      rw [hcard]
      exact hk0
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    have hz' : z ^ k = a := (mem_nthRoots hk0).mp hz
    refine ⟨?_, z, hz'⟩
    apply Nat.dvd_of_mod_eq_zero
    by_contra hr
    have hr0 : 0 < (q - 1) % k := Nat.pos_of_ne_zero hr
    have hsep : (nthRoots k a).Nodup := by
      have hnd : ¬ q ∣ k := fun h => hlt.not_ge (Nat.le_of_dvd hk0 h)
      exact nodup_roots (separable_X_pow_sub_C' q k a hnd ha)
    have hpow (x : ZMod q) (hx : x ^ k = a) :
        x ^ ((q - 1) % k) * a ^ ((q - 1) / k) = 1 := by
      calc
        _ = x ^ ((q - 1) % k) * (x ^ k) ^ ((q - 1) / k) := by rw [hx]
        _ = x ^ (q - 1) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        _ = 1 := ZMod.pow_card_sub_one_eq_one (nz x hx)
    have hsub : nthRoots k a ≤ nthRoots ((q - 1) % k) (z ^ ((q - 1) % k)) := by
      apply (Multiset.le_iff_subset hsep).mpr
      intro x hx
      apply (mem_nthRoots hr0).mpr
      apply mul_right_cancel₀ (pow_ne_zero ((q - 1) / k) ha)
      exact (hpow x ((mem_nthRoots hk0).mp hx)).trans (hpow z hz').symm
    have hle : k ≤ (q - 1) % k := by
      calc
        k = (nthRoots k a).card := hcard.symm
        _ ≤ (nthRoots ((q - 1) % k) (z ^ ((q - 1) % k))).card :=
          Multiset.card_le_card hsub
        _ ≤ (q - 1) % k := card_nthRoots _ _
    exact (Nat.mod_lt (q - 1) hk0).not_ge hle
  · rintro ⟨⟨n, hn⟩, z, hz⟩
    have han : a ^ n = 1 := by
      rw [← hz, ← pow_mul, ← hn]
      exact ZMod.pow_card_sub_one_eq_one (nz z hz)
    have hC : (C a : Polynomial (ZMod q)) ^ n = 1 := by
      rw [← _root_.map_pow, han, C_1]
    have hd := sub_dvd_pow_sub_pow ((X : Polynomial (ZMod q)) ^ k) (C a) n
    rw [← pow_mul, ← hn, hC] at hd
    have hs : (X ^ (q - 1) - 1 : Polynomial (ZMod q)).Splits := by
      apply splits_mul_X.mp
      rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hq.pos]
      exact GaloisField.splits_zmod_X_pow_sub_X q
    have hne : (X ^ (q - 1) - 1 : Polynomial (ZMod q)) ≠ 0 := by
      simpa only [C_1] using X_pow_sub_C_ne_zero (Nat.sub_pos_of_lt hq.one_lt) (1 : ZMod q)
    exact hs.of_dvd hne hd

end FrontierPrime.ES
