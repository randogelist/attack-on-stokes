import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-!
# Conjugacy of the radicals of two

Eisenstein at the prime 2 and Gauss's lemma give a common minimal
polynomial over ℚ. Normality then extends conjugacy to an automorphism.
-/

noncomputable section
namespace FrontierPrime.SC
open Polynomial
set_option autoImplicit false

theorem radical_irreducible {m : ℕ} (hm : 0 < m) :
    Irreducible (X ^ m - C (2 : ℚ)) := by
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime]
    · simpa using Nat.prime_iff_prime_int.mp Nat.prime_two
    · norm_num
  have hmonic : (X ^ m - C (2 : ℤ)).Monic := monic_X_pow_sub_C _ hm.ne'
  have heis : (X ^ m - C (2 : ℤ)).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    apply hmonic.isEisensteinAt_of_mem_of_notMem hp.ne_top
    · intro k hk
      rw [natDegree_X_pow_sub_C] at hk
      rw [coeff_sub, coeff_X_pow, if_neg hk.ne, coeff_C, Ideal.mem_span_singleton]
      split <;> decide
    · rw [coeff_sub, coeff_X_pow, if_neg hm.ne, coeff_C_zero,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      decide
  have hz : Irreducible (X ^ m - C (2 : ℤ)) :=
    heis.irreducible hp hmonic.isPrimitive (by rwa [natDegree_X_pow_sub_C])
  have hq := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hmonic.isPrimitive).mp hz
  have htwo : Int.castRingHom ℚ (2 : ℤ) = 2 := by norm_num
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, htwo] at hq
  exact hq

theorem radical_transitive {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {m : ℕ} (hm : 0 < m) {a b : K} (ha : a ^ m = 2) (hb : b ^ m = 2) :
    ∃ σ : K ≃ₐ[ℚ] K, σ a = b := by
  have hmin (z : K) (hz : z ^ m = 2) :
      X ^ m - C (2 : ℚ) = minpoly ℚ z := by
    refine minpoly.eq_of_irreducible_of_monic (radical_irreducible hm) ?_
      (monic_X_pow_sub_C _ hm.ne')
    rw [_root_.map_sub, _root_.map_pow, aeval_X, aeval_C, hz]
    norm_num
  have hc : IsConjRoot ℚ b a :=
    isConjRoot_def.mpr ((hmin b hb).symm.trans (hmin a ha))
  exact hc.exists_algEquiv

end FrontierPrime.SC
end
