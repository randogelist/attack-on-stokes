import FRONTIER_PRIME.SplittingCriterion.Degree

/-! A single normal field containing the radicals and all roots of unity of
order dividing 8mn. The auxiliary extension is used only to construct
automorphisms. No assertion about its degree is required. -/

namespace FrontierPrime.DF
set_option autoImplicit false

variable {L : Type} [Field L] [NumberField L] {m n N : ℕ}

theorem unit_binomial_primitive (hN : 0 < N)
    (hs : (Polynomial.X ^ N - Polynomial.C 1 : Polynomial L).Splits) :
    ∃ t : L, IsPrimitiveRoot t N := by
  letI : NeZero N := ⟨hN.ne'⟩
  let i := algebraMap L (AlgebraicClosure L)
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure L) N
  have hr : ((Polynomial.X ^ N - Polynomial.C 1 : Polynomial L).map i).IsRoot u := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_one, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hu.pow_eq_one, sub_self]
  obtain ⟨t, ht⟩ := hs.mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero hN _) hr
  refine ⟨t, (IsPrimitiveRoot.map_iff_of_injective (f := i) i.injective).mp ?_⟩
  rw [ht]
  exact hu

theorem unit_binomial_of_dvd (hN : 0 < N) (hd : n ∣ N)
    (hs : (Polynomial.X ^ N - Polynomial.C 1 : Polynomial L).Splits) :
    (Polynomial.X ^ n - Polynomial.C 1 : Polynomial L).Splits := by
  apply hs.of_dvd (Polynomial.X_pow_sub_C_ne_zero hN _)
  obtain ⟨j, hj⟩ := hd
  simpa only [hj, pow_mul, Polynomial.C_1, one_pow] using
    sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial L) ^ n) 1 j

theorem kummer_splits_of_factors
    (ha : (Polynomial.X ^ m - Polynomial.C 2 : Polynomial L).Splits)
    (hu : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial L).Splits) :
    ((kummerPolynomial m n).map (algebraMap ℚ L)).Splits := by
  simpa [kummerPolynomial] using ha.mul hu

end FrontierPrime.DF
