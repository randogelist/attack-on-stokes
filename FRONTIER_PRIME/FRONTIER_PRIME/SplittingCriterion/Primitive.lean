import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! Primitive roots in the radical splitting field and their rational conjugates. -/

set_option autoImplicit false

namespace FrontierPrime.SC

theorem primitive_transitive {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {m : ℕ} (hm : 0 < m) {z w : K} (hz : IsPrimitiveRoot z m)
    (hw : IsPrimitiveRoot w m) : ∃ σ : K ≃ₐ[ℚ] K, σ z = w := by
  have he : minpoly ℚ w = minpoly ℚ z :=
    (Polynomial.cyclotomic_eq_minpoly_rat hw hm).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hz hm)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (E := K)).mp he
  exact ⟨σ, hσ⟩

/-- In the algebraic closure, both a radical and its product with a primitive
root descend to K. Their quotient gives the required primitive root in K. -/
theorem primitive_of_radical_split {K : Type} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m)
    (hs : (Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).Splits) :
    ∃ z : K, IsPrimitiveRoot z m := by
  letI : NeZero m := ⟨hm.ne'⟩
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨g, hg⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure K) hm
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, zero_pow hm.ne'] at ha
    exact (two_ne_zero : (2 : AlgebraicClosure K) ≠ 0) ha.symm
  have descend (b : AlgebraicClosure K) (hb : b ^ m = 2) : ∃ t : K, i t = b := by
    have hr : ((Polynomial.X ^ m - Polynomial.C 2 : Polynomial K).map i).IsRoot b := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, map_ofNat, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hb, sub_self]
    exact hs.mem_range_of_isRoot (Polynomial.monic_X_pow_sub_C _ hm.ne').ne_zero hr
  obtain ⟨x, hx⟩ := descend a ha
  obtain ⟨y, hy⟩ := descend (g * a) (by rw [mul_pow, hg.pow_eq_one, one_mul, ha])
  refine ⟨y / x, ?_⟩
  apply (IsPrimitiveRoot.map_iff_of_injective (f := i) i.injective).mp
  rw [map_div₀, hy, hx, mul_div_cancel_right₀ _ ha0]
  exact hg

end FrontierPrime.SC
