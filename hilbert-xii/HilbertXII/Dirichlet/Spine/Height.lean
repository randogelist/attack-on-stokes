import Mathlib

/-! BX107 and BX109. The bound is on every algebraic conjugate.
An integral coefficient of house strictly below the radix cannot be
a nonzero multiple of that radix in the algebraic integers. -/

namespace HilbertXII.Dirichlet

noncomputable section

open scoped NumberField IntermediateField

/-- All roots conjugate over the rationals are inside the open disc of radius M. -/
def ConjugateBound (M : ℕ) (x : ℂ) : Prop :=
  ∀ y : ℂ, minpoly ℚ y = minpoly ℚ x → ‖y‖ < (M : ℝ)

/-- Restricting to a number field containing the coefficient gives the same bound. -/
theorem ConjugateBound.embedding {M : ℕ} {x : ℂ} (hb : ConjugateBound M x)
    {P : Type*} [Field P] [NumberField P] (σ τ : P →+* ℂ) (z : P) (hz : σ z = x) :
    ‖τ z‖ < (M : ℝ) := by
  apply hb
  rw [← hz]
  exact (minpoly.algHom_eq τ.toRatAlgHom τ.toRatAlgHom.injective z).trans
    (minpoly.algHom_eq σ.toRatAlgHom σ.toRatAlgHom.injective z).symm

/-- The nonzero integral quotient would have a conjugate of modulus at least one. -/
theorem not_integral_div_of_conjugateBound {M : ℕ} {z : ℂ}
    (hM : 2 ≤ M) (hz : z ≠ 0) (hb : ConjugateBound M z) :
    ¬ IsIntegral ℤ (z / (M : ℂ)) := by
  intro hi
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  let y := z / (M : ℂ)
  have hy : IsIntegral ℚ y := hi.tower_top
  let P : IntermediateField ℚ ℂ := ℚ⟮y⟯
  letI : FiniteDimensional ℚ P := IntermediateField.adjoin.finiteDimensional hy
  letI : NumberField P := NumberField.of_module_finite ℚ P
  let x : P := ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩
  have hxy : algebraMap P ℂ x = y := rfl
  have hix : IsIntegral ℤ x := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (x := x) (algebraMap P ℂ).injective).mp
    rw [hxy]
    exact hi
  have hnx : x ≠ 0 := by
    intro he
    rw [he, map_zero] at hxy
    exact (div_ne_zero hz hm) hxy.symm
  let a : 𝓞 P := ⟨x, hix⟩
  have ha : a ≠ 0 := fun he => hnx (congrArg (fun v : 𝓞 P => (v : P)) he)
  obtain ⟨τ, hτ⟩ := NumberField.exists_conjugate_one_le_norm ha
  change 1 ≤ ‖τ x‖ at hτ
  have he : algebraMap P ℂ ((M : P) * x) = z := by
    rw [map_mul, map_natCast, hxy]
    unfold y
    field_simp
  have ht := hb.embedding (algebraMap P ℂ) τ _ he
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at ht
  exact ht.not_ge (le_mul_of_one_le_right (Nat.cast_nonneg M) hτ)

/-- The last nonzero coefficient in a vanishing radix expansion is divisible by M.
This is the only combinatorial step in the simultaneous nonvanishing argument. -/
theorem integral_div_of_weight_sum {l M : ℕ} (b : Fin l → ℂ) (hM : 2 ≤ M)
    (hi : ∀ j, IsIntegral ℤ (b j)) (hne : ∃ j, b j ≠ 0)
    (hs : (∑ j : Fin l, ((M : ℂ) ^ (j.val + 1))⁻¹ * b j) = 0) :
    ∃ k, b k ≠ 0 ∧ IsIntegral ℤ (b k / (M : ℂ)) := by
  classical
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  let s := Finset.univ.filter fun j => b j ≠ 0
  have hS : s.Nonempty := by
    obtain ⟨i, hi'⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩⟩
  let k := s.max' hS
  have hk : k ∈ s := Finset.max'_mem s hS
  refine ⟨k, (Finset.mem_filter.mp hk).2, ?_⟩
  let f : Fin l → ℂ := fun j =>
    (M : ℂ) ^ k.val * (((M : ℂ) ^ (j.val + 1))⁻¹ * b j)
  have hsum : (∑ j, f j) = 0 := by
    unfold f
    rw [← Finset.mul_sum, hs, mul_zero]
  have htop : f k = b k / (M : ℂ) := by
    unfold f
    rw [pow_succ]
    field_simp
  have hrest : IsIntegral ℤ (∑ j ∈ Finset.univ.erase k, f j) := by
    apply IsIntegral.sum
    intro j hj
    by_cases hjz : b j = 0
    · simpa [f, hjz] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
    have hjm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩
    have hjk : j < k := lt_of_le_of_ne (Finset.le_max' s j hjm) (Finset.mem_erase.mp hj).1
    have hh : j.val + 1 ≤ k.val := hjk
    have hp : (M : ℂ) ^ k.val =
        (M : ℂ) ^ (k.val - (j.val + 1)) * (M : ℂ) ^ (j.val + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hh]
    have hmi : IsIntegral ℤ (M : ℂ) := isIntegral_natCast _
    unfold f
    rw [hp, mul_assoc, ← mul_assoc ((M : ℂ) ^ (j.val + 1)),
      mul_inv_cancel₀ (pow_ne_zero _ hm), one_mul]
    exact (hmi.pow _).mul (hi j)
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ k), htop] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum]
  exact hrest.neg

/-- BX107. The weights can be chosen before knowing any of the nonzero indices. -/
theorem weighted_sum_ne_zero {l M : ℕ} (b : Fin l → ℂ) (hM : 2 ≤ M)
    (hi : ∀ j, IsIntegral ℤ (b j)) (hb : ∀ j, ConjugateBound M (b j))
    (hne : ∃ j, b j ≠ 0) :
    (∑ j : Fin l, ((M : ℂ) ^ (j.val + 1))⁻¹ * b j) ≠ 0 := by
  intro hs
  obtain ⟨k, hk, hi'⟩ := integral_div_of_weight_sum b hM hi hne hs
  exact not_integral_div_of_conjugateBound hM hk (hb k) hi'

/-- BX109. One conjugate of an integral nonzero number is separated
from zero in terms of a common upper bound for the other conjugates. -/
theorem integer_norm_lower {P : Type*} [Field P] [NumberField P] {x : P} {R : ℝ}
    (σ : P →+* ℂ) (hx : IsIntegral ℤ x) (hne : x ≠ 0) (h : ∀ τ : P →+* ℂ, ‖τ x‖ ≤ R) :
    1 ≤ ‖σ x‖ * R ^ (Module.finrank ℚ P - 1) := by
  let a : 𝓞 P := ⟨x, hx⟩
  have ha : a ≠ 0 := fun he => hne (congrArg (fun v : 𝓞 P => (v : P)) he)
  have hlo : (1 : ℝ) ≤ ‖Algebra.norm ℚ x‖ := by
    change (1 : ℝ) ≤ ‖Algebra.norm ℚ (a : P)‖
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Algebra.coe_norm_int,
      Rat.cast_intCast, ← Int.cast_one, ← Int.cast_abs, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)
  have hhouse : NumberField.house x ≤ R :=
    (NumberField.canonicalEmbedding.norm_le_iff x R).mpr h
  exact (hlo.trans (NumberField.norm_norm_le_norm_mul_house_pow x σ)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NumberField.house_nonneg x) hhouse _)
      (norm_nonneg _))

/-- BX109 in the scaling of (180). The input x is the denominator-cleared mode. -/
theorem scaled_integer_norm_lower {P : Type*} [Field P] [NumberField P]
    {x : P} {z : ℂ} {M l r D k : ℕ} (σ : P →+* ℂ)
    (hx : IsIntegral ℤ x) (hne : x ≠ 0) (hM : 2 ≤ M)
    (hr : r ≤ D) (hD : 0 < D) (hd : Module.finrank ℚ P ≤ k * D)
    (hs : σ x = (r : ℂ) * (M : ℂ) ^ l * z)
    (hb : ∀ τ : P →+* ℂ, ‖τ x‖ ≤ (M : ℝ) ^ l) :
    ((D : ℝ) * (M : ℝ) ^ (l * (k * D)))⁻¹ ≤ ‖z‖ := by
  have hl := integer_norm_lower σ hx hne hb
  rw [hs, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast] at hl
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hr' : (r : ℝ) ≤ D := by exact_mod_cast hr
  have hpos : 0 < Module.finrank ℚ P := Module.finrank_pos
  have hpow : ((M : ℝ) ^ l) ^ Module.finrank ℚ P ≤ ((M : ℝ) ^ l) ^ (k * D) :=
    pow_le_pow_right₀ (one_le_pow₀ hM') hd
  have hMpos : 0 < M := by omega
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  calc
    (1 : ℝ) ≤ _ := hl
    _ = (r : ℝ) * ((M : ℝ) ^ l) ^ Module.finrank ℚ P * ‖z‖ := by
      rw [show ((M : ℝ) ^ l) ^ Module.finrank ℚ P =
          ((M : ℝ) ^ l) ^ (Module.finrank ℚ P - 1) * ((M : ℝ) ^ l) by
            rw [← pow_succ, Nat.sub_add_cancel hpos]]
      ring
    _ ≤ (D : ℝ) * ((M : ℝ) ^ l) ^ (k * D) * ‖z‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hr' hpow (by positivity) (by positivity)) (norm_nonneg _)
    _ = _ := by rw [← pow_mul]

end
end HilbertXII.Dirichlet
