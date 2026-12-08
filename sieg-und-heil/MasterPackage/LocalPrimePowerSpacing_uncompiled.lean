import MasterPackage.AffinePrimePowerNativeBoundV32

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.LocalPrimePowerSpacing_uncompiled

open AffinePrimePowerNativeBoundV32

/-! UNCOMPILED. The fixed-exponent separation of proper powers allows
a local count, rather than a full-prefix square-root estimate. For q > 0
with q^2 <= A, each exponent and quotient block contains at most one
power in [A,B]. The exponent is bounded by Nat.log 2 B. -/

/-- Distinct increasing powers above q^2 at the same exponent k >= 2
are separated by at least q. -/
theorem same_exponent_power_separation
    (q a b k : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (hk : 2 ≤ k) (hLower : q ^ 2 ≤ a ^ k) :
    a ^ k + q ≤ b ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
  have hpow : a ^ (j + 2) ≤ (a ^ (j + 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ha (by omega)
  have hq : q ≤ a ^ (j + 1) := by
    by_contra hn
    have hlt : a ^ (j + 1) < q := lt_of_not_ge hn
    have hqpos : 0 < q := by omega
    have h1 := Nat.mul_le_mul_right (a ^ (j + 1)) hlt.le
    have h2 := Nat.mul_lt_mul_of_pos_left hlt hqpos
    have hs : (a ^ (j + 1)) ^ 2 < q ^ 2 := by
      simpa only [pow_two] using h1.trans_lt h2
    exact (not_lt_of_ge (hLower.trans hpow)) hs
  have hbase : a ^ (j + 1) ≤ b ^ (j + 1) :=
    Nat.pow_le_pow_left hab.le _
  have haEq : a ^ (j + 2) = a ^ (j + 1) * a := by rw [pow_succ]
  have hbEq : b ^ (j + 2) = b ^ (j + 1) * b := by rw [pow_succ]
  rw [haEq, hbEq]
  calc
    _ ≤ a ^ (j + 1) * a + a ^ (j + 1) := Nat.add_le_add_left hq _
    _ = a ^ (j + 1) * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ _ := Nat.mul_le_mul hbase (by omega)

/-- Equal integer quotients put two natural numbers at distance less
than the positive block length. -/
theorem same_block_lt_add (q x y : ℕ) (hq : 0 < q)
    (h : x / q = y / q) : y < x + q := by
  have hx := Nat.mod_add_div x q
  have hy := Nat.mod_add_div y q
  have hr := Nat.mod_lt y hq
  rw [← h] at hy
  omega

theorem same_power_same_block_eq
    (q a b k : ℕ) (hq : 0 < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk : 2 ≤ k) (hA : q ^ 2 ≤ a ^ k) (hB : q ^ 2 ≤ b ^ k)
    (h : a ^ k / q = b ^ k / q) : a ^ k = b ^ k := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact False.elim ((not_lt_of_ge
      (same_exponent_power_separation q a b k ha hab hk hA))
        (same_block_lt_add q (a ^ k) (b ^ k) hq h))
  · rw [hab]
  · exact False.elim ((not_lt_of_ge
      (same_exponent_power_separation q b a k hb hba hk hB))
        (same_block_lt_add q (b ^ k) (a ^ k) hq h.symm))

/-- The support is literal nonzero Mangoldt weight away from primes. -/
def properPowerSupport (A B : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc A B).filter (fun n => higherPowerWeight n ≠ 0)

theorem mem_properPowerSupport (A B n : ℕ) :
    n ∈ properPowerSupport A B ↔
      A ≤ n ∧ n ≤ B ∧ higherPowerWeight n ≠ 0 := by
  classical
  simp [properPowerSupport, Finset.mem_Icc, and_assoc]

/-- Mathlib's native prime-power characterization gives a bounded exponent.
Non-primality eliminates exponent one. -/
theorem properPower_has_bounded_exponent (n B : ℕ)
    (hnB : n ≤ B) (hn : higherPowerWeight n ≠ 0) :
    ∃ k a : ℕ, k ≤ Nat.log 2 B ∧ 2 ≤ k ∧ 1 ≤ a ∧ n = a ^ k := by
  have hNotPrime : ¬ n.Prime := by
    intro hp
    exact hn (by simp [higherPowerWeight, hp])
  have hm : ArithmeticFunction.vonMangoldt n ≠ 0 := by
    simpa [higherPowerWeight, hNotPrime] using hn
  obtain ⟨k, hk, hkpos, a, _ha, heq, hp⟩ :=
    (isPrimePow_nat_iff_bounded_log n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm)
  have hk2 : 2 ≤ k := by
    by_contra h
    have hOne : k = 1 := by omega
    have he : n = a := by simpa [hOne] using heq
    exact hNotPrime (by rw [he]; exact hp)
  exact ⟨k, a, hk.trans (Nat.log_mono_right hnB), hk2, hp.one_le, heq⟩

/-- Inject proper powers into a finite exponent-by-quotient grid.
Different exponents may share a block, but each fixed exponent cannot. -/
theorem LOCAL_PROPER_POWER_SUPPORT_CARD
    (A B q : ℕ) (hq : 0 < q) (hA : q ^ 2 ≤ A) :
    (properPowerSupport A B).card ≤
      (Nat.log 2 B + 1) * (B / q + 1 - A / q) := by
  classical
  let s := properPowerSupport A B
  have hRep : ∀ n : ℕ, ∃ k a : ℕ, n ∈ s →
      k ≤ Nat.log 2 B ∧ 2 ≤ k ∧ 1 ≤ a ∧ n = a ^ k := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨_hlo, hhi, hw⟩ :=
        (mem_properPowerSupport A B n).mp hn
      obtain ⟨k, a, hk, hk2, ha, heq⟩ :=
        properPower_has_bounded_exponent n B hhi hw
      exact ⟨k, a, fun _ => ⟨hk, hk2, ha, heq⟩⟩
    · exact ⟨0, 0, fun h => False.elim (hn h)⟩
  choose k a hWitness using hRep
  let t := (Finset.range (Nat.log 2 B + 1)).product (Finset.Icc (A / q) (B / q))
  let f : ℕ → ℕ × ℕ := fun n => (k n, n / q)
  have hMaps : Set.MapsTo f (s : Set ℕ) (t : Set (ℕ × ℕ)) := by
    intro n hn
    change n ∈ s at hn
    change (k n, n / q) ∈ t
    obtain ⟨hlo, hhi, _⟩ := (mem_properPowerSupport A B n).mp hn
    have hk := (hWitness n hn).1
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_Icc.mpr
          ⟨Nat.div_le_div_right hlo, Nat.div_le_div_right hhi⟩⟩
  have hInj : Set.InjOn f (s : Set ℕ) := by
    intro x hx y hy hxy
    change x ∈ s at hx
    change y ∈ s at hy
    change (k x, x / q) = (k y, y / q) at hxy
    have hK : k x = k y := congrArg Prod.fst hxy
    have hQ : x / q = y / q := congrArg Prod.snd hxy
    obtain ⟨_hxk, hxk2, hxa, hxEq⟩ := hWitness x hx
    obtain ⟨_hyk, _hyk2, hya, hyEq⟩ := hWitness y hy
    have hxlo : q ^ 2 ≤ a x ^ k x := by
      rw [← hxEq]
      exact hA.trans ((mem_properPowerSupport A B x).mp hx).1
    have hylo : q ^ 2 ≤ a y ^ k x := by
      rw [hK, ← hyEq]
      exact hA.trans ((mem_properPowerSupport A B y).mp hy).1
    have hQ' : a x ^ k x / q = a y ^ k x / q := by
      rw [← hxEq, hK, ← hyEq]
      exact hQ
    calc
      x = a x ^ k x := hxEq
      _ = a y ^ k x :=
        same_power_same_block_eq q (a x) (a y) (k x)
          hq hxa hya hxk2 hxlo hylo hQ'
      _ = y := by rw [hK, ← hyEq]
  have hc := Finset.card_le_card_of_injOn f hMaps hInj
  simpa [s, t, Finset.card_product, Nat.card_Icc] using hc

def localHigherPowerMass (A B : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc A B, higherPowerWeight n

/-- Every surviving summand is bounded by log B. The local estimate uses
the number of quotient blocks, not the entire prefix through B. -/
theorem LOCAL_HIGHER_POWER_MASS_BOUND
    (A B q : ℕ) (hq : 0 < q) (hA : q ^ 2 ≤ A) (hB : 1 ≤ B) :
    localHigherPowerMass A B ≤
      (((Nat.log 2 B + 1) * (B / q + 1 - A / q) : ℕ) : ℝ) *
        Real.log (B : ℝ) := by
  classical
  let s := properPowerSupport A B
  have hEq : (∑ n ∈ s, higherPowerWeight n) = localHigherPowerMass A B := by
    unfold localHigherPowerMass
    dsimp [s, properPowerSupport]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
  have hlog : 0 ≤ Real.log (B : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hB)
  have hCount : (s.card : ℝ) ≤
      (((Nat.log 2 B + 1) * (B / q + 1 - A / q) : ℕ) : ℝ) := by
    have hc : s.card ≤ (Nat.log 2 B + 1) * (B / q + 1 - A / q) :=
      LOCAL_PROPER_POWER_SUPPORT_CARD A B q hq hA
    exact_mod_cast hc
  rw [← hEq]
  calc
    _ ≤ ∑ _n ∈ s, Real.log (B : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hlo, hhi, _⟩ := (mem_properPowerSupport A B n).mp hn
      have hn0 : 0 < n := (pow_pos hq 2).trans_le (hA.trans hlo)
      unfold higherPowerWeight
      split_ifs
      · exact hlog
      · exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hhi))
    _ = (s.card : ℝ) * Real.log (B : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount hlog

end MasterPackage.LocalPrimePowerSpacing_uncompiled
