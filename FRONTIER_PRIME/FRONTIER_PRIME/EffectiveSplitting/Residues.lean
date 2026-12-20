import FRONTIER_PRIME.EffectiveSplitting.PrimeWindow
import FRONTIER_PRIME.EffectiveSplitting.PowerTest
import FRONTIER_PRIME.EffectiveSplitting.PolynomialTest

/-! The two binomials are tested separately. They need not be relatively
prime after reduction modulo q. -/

noncomputable section
namespace FrontierPrime.ES
open scoped Classical
set_option autoImplicit false

def splitTest (m n q : ℕ) : Prop :=
  Nat.Prime q ∧
  (Polynomial.X ^ m - Polynomial.C 2 : Polynomial (ZMod q)).Splits ∧
  (Polynomial.X ^ n - Polynomial.C 1 : Polynomial (ZMod q)).Splits

def windowCount (P : ℕ → ℕ → ℕ → Prop) (m n u v : ℕ) : ℝ :=
  (((Finset.Ioc u v).filter (P m n)).card : ℝ)

/-- The coprimality assumption is used when combining the two divisibilities. -/
theorem exponent_iff_split {m n q : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hc : Nat.Coprime n m) (hmq : m < q) (hnq : n < q) :
    exponentTest m n q ↔ splitTest m n q := by
  by_cases hp : Nat.Prime q
  · have hq : 2 < q := hm.trans_lt hmq
    have hm1 : 1 ≤ m := by omega
    letI : Fact q.Prime := ⟨hp⟩
    have htwo : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by rwa [Nat.cast_two])
      exact hq.not_ge (Nat.le_of_dvd (by decide : 0 < 2) hd)
    unfold splitTest
    rw [binomial_splits hp hm1 hmq htwo, binomial_splits hp hn hnq
      (one_ne_zero : (1 : ZMod q) ≠ 0)]
    constructor
    · rintro ⟨_,hd,ht⟩
      have hd₁ : m ∣ q - 1 := dvd_trans (dvd_mul_right m n) hd
      have hd₂ : n ∣ q - 1 := dvd_trans (dvd_mul_left n m) hd
      exact ⟨hp, ⟨hd₁, (mersenne_power_test hp hq hm1 hd₁).mp ht⟩,
        hd₂, 1, one_pow n⟩
    · rintro ⟨_,⟨hd₁,ht⟩,hd₂,_⟩
      exact ⟨hp, hc.symm.mul_dvd_of_dvd_of_dvd hd₁ hd₂,
        (mersenne_power_test hp hq hm1 hd₁).mpr ht⟩
  · simp [exponentTest, splitTest, hp]

theorem modulus_le_window {X n : ℕ} (hn : 1 ≤ n) (hnx : n ^ 10 ≤ X) : n ≤ X := by
  have hn10 : n ≤ n ^ 10 := by
    simpa only [pow_one] using pow_le_pow_right₀ hn (by decide : (1 : ℕ) ≤ 10)
  exact hn10.trans hnx

theorem window_start {X m n : ℕ} (hX : 1 ≤ X) (hm : 2 ≤ m) (hnx : n ≤ X) :
    m ≤ m * X + 1 ∧ n ≤ m * X + 1 ∧ m * X + 1 ≤ m * (2 * X) + 1 := by
  have hmX : m ≤ m * X := le_mul_of_one_le_right (Nat.zero_le m) hX
  have hX' : X ≤ m * X := le_mul_of_one_le_left (Nat.zero_le X) (by omega)
  have hv := Nat.mul_le_mul_left m (show X ≤ 2 * X by omega)
  omega

/-- The finite identity holds on the larger range n ≤ X. -/
theorem progression_split_count {X m n : ℕ} (hX : 1 ≤ X) (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hnx : n ≤ X) (hc : Nat.Coprime n m) :
    progressionCount X m n = windowCount splitTest m n (m * X + 1) (m * (2 * X) + 1) := by
  obtain ⟨hma,hna,_⟩ := window_start hX hm hnx
  have heq : (primeWindow X m).filter (exponentTest m n) =
      (primeWindow X m).filter (splitTest m n) := by
    ext q
    simp only [Finset.mem_filter]
    refine and_congr_right fun h => ?_
    have hq := (Finset.mem_Ioc.mp h).1
    exact exponent_iff_split hm hn hc (hma.trans_lt hq) (hna.trans_lt hq)
  rw [progression_window X m n hX hm hn, heq] <;> rfl

end FrontierPrime.ES
end
