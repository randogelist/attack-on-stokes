import Mathlib

/-!
A finite family of signed coefficient boxes for an arbitrary real input.
Each digit i represents the coefficient of X^(i+1). The constant term is
handled by integer translation in the separation test.
-/
set_option autoImplicit false

namespace PrimeHarness

open Polynomial

/-- At stage d there are d digits, each representing an integer in [-d,d].
Stage zero consists of one empty code. -/
abbrev PolyCode (d : ℕ) := Fin d → Fin (d + d + 1)

/-- The polynomial before multiplication by X, in increasing degree order. -/
noncomputable def polyBody (d : ℕ) (a : PolyCode d) : Polynomial ℤ :=
  ∑ j : Fin d, Polynomial.monomial j.val (((a j).val : ℤ) - (d : ℤ))

theorem body_coeff (d : ℕ) (a : PolyCode d) (i : Fin d) :
    (polyBody d a).coeff i.val = ((a i).val : ℤ) - (d : ℤ) := by
  rw [polyBody, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · exact Polynomial.coeff_monomial_same _ _
  · intro j _ hj
    have hji : j.val ≠ i.val := fun h => hj (Fin.ext h)
    exact Polynomial.coeff_monomial_of_ne _ hji.symm
  · simp

theorem body_above (d : ℕ) (a : PolyCode d) (i : ℕ) (h : d ≤ i) :
    (polyBody d a).coeff i = 0 := by
  rw [polyBody, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have hji : j.val ≠ i := (j.isLt.trans_le h).ne
  exact Polynomial.coeff_monomial_of_ne _ hji.symm

theorem body_injective (d : ℕ) : Function.Injective (polyBody d) := by
  intro a b hab
  funext i
  have he : ((a i).val : ℤ) - (d : ℤ) = ((b i).val : ℤ) - (d : ℤ) := by
    rw [← body_coeff d a i, ← body_coeff d b i, hab]
  apply Fin.ext
  omega

noncomputable def coeffBound (P : Polynomial ℤ) : ℕ :=
  P.support.sup (fun i => max (P.coeff i).toNat (-(P.coeff i)).toNat)

private theorem abs_coeff_le (P : Polynomial ℤ) (i : ℕ) :
    max (P.coeff i).toNat (-(P.coeff i)).toNat ≤ coeffBound P := by
  by_cases h : P.coeff i = 0
  · simp [h]
  · exact Finset.le_sup (f := fun j => max (P.coeff j).toNat (-(P.coeff j)).toNat)
      (Polynomial.mem_support_iff.mpr h)

/-- Every polynomial occurs as a body at all sufficiently large stages. -/
theorem body_coverage (P : Polynomial ℤ) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∃ a : PolyCode d, polyBody d a = P := by
  refine ⟨max (P.natDegree + 1) (coeffBound P), ?_⟩
  intro d hd
  obtain ⟨hdeg, hbound⟩ := max_le_iff.mp hd
  have hb (i : ℕ) : (P.coeff i).toNat ≤ d ∧ (-(P.coeff i)).toNat ≤ d :=
    max_le_iff.mp ((abs_coeff_le P i).trans hbound)
  let a : PolyCode d := fun j =>
    ⟨(P.coeff j.val + (d : ℤ)).toNat, by
      have := hb j.val
      omega⟩
  refine ⟨a, ?_⟩
  apply Polynomial.ext
  intro i
  by_cases hi : i < d
  · have he : (polyBody d a).coeff i = ((P.coeff i + (d : ℤ)).toNat : ℤ) - d :=
      body_coeff d a ⟨i, hi⟩
    rw [he]
    have := hb i
    omega
  · rw [body_above d a i (le_of_not_gt hi), coeff_eq_zero_of_natDegree_lt
        (show P.natDegree < i by omega)]

/-- Evaluation of the encoded polynomial with zero constant coefficient. -/
noncomputable def polyValue (y : ℝ) (d : ℕ) (a : PolyCode d) : ℝ :=
  aeval y (X * polyBody d a)

/-- Two different codes cannot differ by an integer at a transcendental input. -/
theorem poly_exact (y : ℝ) :
    Transcendental ℤ y → ∀ d : ℕ, ∀ a b : PolyCode d, a ≠ b → ∀ k : ℤ,
      polyValue y d a - polyValue y d b ≠ (k : ℝ) := by
  intro ht d a b hab k he
  apply ht
  refine ⟨X * polyBody d a - X * polyBody d b - C k, ?_, ?_⟩
  · intro hz
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff 0) hz
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
    have hk : k = 0 := by omega
    subst k
    rw [map_zero, sub_zero, ← mul_sub] at hz
    have hd := (mul_eq_zero.mp hz).resolve_left Polynomial.X_ne_zero
    exact hab (body_injective d (sub_eq_zero.mp hd))
  · unfold polyValue at he
    rw [map_sub, map_sub, he, aeval_C] <;> simp

/-- A nonzero annihilating polynomial P gives a persistent collision between
the codes for X * P and zero, including when y itself is zero. -/
theorem poly_obstruction (y : ℝ) :
    ¬ Transcendental ℤ y → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      ∃ a b : PolyCode d, a ≠ b ∧ ∃ k : ℤ,
        polyValue y d a - polyValue y d b = (k : ℝ) := by
  intro ht
  have halg : IsAlgebraic ℤ y := by
    by_contra hn
    exact ht hn
  obtain ⟨P, hp, hz⟩ := halg
  obtain ⟨D, hD⟩ := body_coverage P
  obtain ⟨E, hE⟩ := body_coverage 0
  refine ⟨max D E, ?_⟩
  intro d hd
  obtain ⟨hd₁, hd₂⟩ := max_le_iff.mp hd
  obtain ⟨a, ha⟩ := hD d hd₁
  obtain ⟨b, hb⟩ := hE d hd₂
  refine ⟨a, b, ?_, 0, ?_⟩
  · intro he
    subst b
    exact hp (ha.symm.trans hb)
  · unfold polyValue
    rw [ha, hb, mul_zero, map_zero, sub_zero, map_mul, hz, mul_zero, Int.cast_zero]

end PrimeHarness
