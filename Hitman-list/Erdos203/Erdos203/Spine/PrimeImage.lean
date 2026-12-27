import Erdos203.Spine.Witness
import Mathlib.Data.Nat.MaxPowDiv

/-! Removing all powers of 2 and 3 from prime predecessors. -/

set_option autoImplicit false

namespace Erdos203

/-- The factor left after dividing out the full powers of 2 and 3. -/
def core6 (n : ℕ) : ℕ := (n.divMaxPow 2).divMaxPow 3

private theorem strip_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) :
    n.divMaxPow p = n := by
  unfold Nat.divMaxPow
  rw [Nat.maxPowDvdDiv_of_not_dvd h]

/-- All exponent pairs over the same coprime base have the same image. -/
theorem core6_scale {m : ℕ} (hm : m.Coprime 6) (k l : ℕ) :
    core6 (2 ^ k * 3 ^ l * m) = m := by
  have h2 : Nat.Coprime 2 m := (hm.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 : Nat.Coprime 3 m := (hm.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have h23 : Nat.Coprime 2 (3 ^ l * m) :=
    ((by decide : Nat.Coprime 2 3).pow_right l).mul_right h2
  unfold core6
  rw [Nat.mul_assoc, Nat.divMaxPow_base_pow_mul (by decide : (2 : ℕ) ≠ 0),
    strip_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp h23),
    Nat.divMaxPow_base_pow_mul (by decide : (3 : ℕ) ≠ 0),
    strip_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp h3)]

/-- Reconstruct the original number, with the second valuation taken after division. -/
theorem core6_reconstruct (n : ℕ) :
    2 ^ padicValNat 2 n * 3 ^ padicValNat 3 (n.divMaxPow 2) * core6 n = n := by
  unfold core6
  rw [Nat.mul_assoc, Nat.pow_padicValNat_mul_divMaxPow 3 (n.divMaxPow 2),
    Nat.pow_padicValNat_mul_divMaxPow 2 n]

/-- A fixed admissible base works exactly when no prime predecessor maps to it. -/
theorem isWitness_iff_omitted (m : ℕ) :
    IsWitness m ↔ m.Coprime 6 ∧ ∀ p : ℕ, p.Prime → core6 (p - 1) ≠ m := by
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, ?_⟩
    intro p hp he
    have hr := core6_reconstruct (p - 1)
    rw [he] at hr
    apply hn (padicValNat 2 (p - 1)) (padicValNat 3 ((p - 1).divMaxPow 2))
    rw [hr, Nat.sub_add_cancel hp.pos]
    exact hp
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro k l hp
    apply h _ hp
    rw [Nat.add_sub_cancel]
    exact core6_scale hc k l

end Erdos203
