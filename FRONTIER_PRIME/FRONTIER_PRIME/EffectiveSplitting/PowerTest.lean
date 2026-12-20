import FRONTIER_PRIME.Spine.Kummer

/-!
# The residue condition for the Kummer polynomial

For q prime and q - 1 = m n, the m-th powers in the group of units
are exactly the units whose n-th power is one.
-/

namespace FrontierPrime.ES
set_option autoImplicit false

private theorem mersenne_cast_iff (q n : ℕ) :
    q ∣ mersenne n ↔ (2 : ZMod q) ^ n = 1 := by
  have h : (mersenne n : ZMod q) + 1 = (2 : ZMod q) ^ n := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_two] using
      congrArg (fun k : ℕ => (k : ZMod q)) (succ_mersenne n)
  rw [← ZMod.natCast_eq_zero_iff, ← h, add_eq_right]

private theorem unit_power_of_pow_eq_one {q m n : ℕ} [Fact q.Prime]
    (hn : 0 < n) (hcard : m * n = q - 1)
    (a : (ZMod q)ˣ) (ha : a ^ n = 1) : ∃ z : (ZMod q)ˣ, z ^ m = a := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hgcard : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units]
  obtain ⟨r,hr⟩ : a ∈ Submonoid.powers g :=
    mem_powers_iff_mem_zpowers.mpr (hg a)
  change g ^ r = a at hr
  have hd : m * n ∣ r * n := by
    rw [hcard, ← hgcard]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hr, ha]
  obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_right hn hd
  refine ⟨g ^ k, ?_⟩
  rw [← pow_mul, Nat.mul_comm k m, ← hk, hr]

/-- At an odd prime with m dividing q - 1, the Mersenne divisibility
test is equivalent to the existence of a root of X^m - 2 modulo q. -/
theorem mersenne_power_test {q m : ℕ} (hq : Nat.Prime q) (hq2 : 2 < q)
    (hm : 1 ≤ m) (hd : m ∣ q-1) :
    q ∣ mersenne ((q-1)/m) ↔ ∃ z : ZMod q, z ^ m = 2 := by
  letI : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have h : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by rwa [Nat.cast_two])
    exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide : 0 < 2) h)
  have hcard : m * ((q-1)/m) = q - 1 := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hd]
  have hn : 0 < (q-1)/m :=
    Nat.div_pos (Nat.le_of_dvd (by omega : 0 < q - 1) hd) hm
  rw [mersenne_cast_iff]
  constructor
  · intro h
    have hu : (Units.mk0 (2 : ZMod q) htwo) ^ ((q-1)/m) = 1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using h
    obtain ⟨z,hz⟩ := unit_power_of_pow_eq_one hn hcard _ hu
    refine ⟨(z : ZMod q), ?_⟩
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
      congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hz
  · rintro ⟨z,hz⟩
    have hz0 : z ≠ 0 := by
      intro he
      rw [he, zero_pow (show m ≠ 0 by omega)] at hz
      exact htwo hz.symm
    rw [← hz, ← pow_mul, hcard]
    exact ZMod.pow_card_sub_one_eq_one hz0

end FrontierPrime.ES
