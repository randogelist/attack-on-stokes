import PreLean.Spine.Admission.PAHVRBRAsymptotics
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Support of the weighted Dirichlet coefficients

An infinite set of zeros of the ordinary GP coefficients would force the
whole gradient to vanish. Consequently a nonzero gradient can lose only
finitely many prime powers after von Mangoldt weighting.
-/

namespace Secondgen.Admission

open Filter

private theorem brSupport_iff (p : Poly) (n : ℕ) :
    mangoldtBeta p.vars p n ≠ 0 ↔ IsPrimePow (n + 1) ∧ beta p.vars p n ≠ 0 := by
  rw [mangoldtBeta, mul_ne_zero_iff, Complex.ofReal_ne_zero,
    ArithmeticFunction.vonMangoldt_ne_zero_iff]

theorem brSupport_eventually (p : Poly) (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∀ᶠ n in atTop, mangoldtBeta p.vars p n ≠ 0 ↔ IsPrimePow (n + 1) := by
  have hb : ∀ᶠ n in atTop, beta p.vars p n ≠ 0 := by
    refine (not_frequently (p := fun n => beta p.vars p n = 0)).mp ?_
    intro h
    have hU : (Nat.succ '' {n | beta p.vars p n = 0}).Infinite :=
      (Nat.frequently_atTop_iff_infinite.mp h).image Nat.succ_injective.injOn
    obtain ⟨i, hi, hne⟩ := hg
    apply hne
    refine gradient_of_beta_zero_on p.vars p _ hU ?_ i hi
    rintro n ⟨m, hm, he⟩
    obtain rfl : m = n := Nat.succ_injective he
    exact hm
  filter_upwards [hb] with n hn
  exact (brSupport_iff p n).trans (and_iff_left hn)

/-- Every fixed index has a next nonzero coefficient at a prime power. -/
theorem brSupport_next (p : Poly) (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) (d : ℕ) :
    ∃ m : ℕ, d < m ∧ IsPrimePow (m + 1) ∧
      (∀ i, d < i → i < m → mangoldtBeta p.vars p i = 0) ∧
      mangoldtBeta p.vars p m ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, d < n ∧ mangoldtBeta p.vars p n ≠ 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (brSupport_eventually p hg)
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (N + d + 2)
    refine ⟨q - 1, by omega, (hN (q - 1) (by omega)).mpr ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact hp.prime.isPrimePow
  obtain ⟨hd, hm⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hd, ((brSupport_iff p _).mp hm).1, ?_, hm⟩
  intro i hi him
  by_contra hn
  exact Nat.find_min hex him ⟨hi, hn⟩

/-- For the value coordinate at 3 the support statement holds from the start. -/
theorem brSupport_X00 (n : ℕ) :
    mangoldtBeta (MvPolynomial.X (0, 0) : Poly).vars (MvPolynomial.X (0, 0)) n ≠ 0 ↔
      IsPrimePow (n + 1) := by
  rw [MvPolynomial.vars_X, BRRow.value_atom, pow_zero, mul_one, BRRow.rowAtom,
    mul_ne_zero_iff, Complex.ofReal_ne_zero, Complex.ofReal_ne_zero,
    ArithmeticFunction.vonMangoldt_ne_zero_iff, and_iff_left (GP.weight_pos n).ne']

end Secondgen.Admission
