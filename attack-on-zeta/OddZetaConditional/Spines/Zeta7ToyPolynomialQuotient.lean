import OddZetaConditional.Spines.Zeta7ToyLeadingValuation

/-!
# Monic polynomial division in the fixed-q = 13 toy

These are the actual integer polynomials from the finite construction:

* `toyW = (X + 169)^78`;
* `toyD = product_(j = 26, 39, ..., 182) (X + j^2)`;
* `toyQ n` is the monic quotient of `toyW * X^n` by `toyD`.

The quotient reduces to `X^(65+n)` modulo 169, for every natural n.
Consequently its difference from that monomial is 169 times an integer
polynomial. This supplies the polynomial-division part of the actual
moment reduction, without a supplied quotient or congruence hypothesis.

Bernoulli moment reduction and pole contributions are separate edges.
PREPARED_SOURCE: no native elaboration result is attached to this file.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.Zeta7ToyPolynomialQuotient

open scoped BigOperators
open Polynomial Zeta7ToyLeadingValuation

/-- The repeated zero at the square of thirteen. -/
def toyW : ℤ[X] := (X + C 169) ^ 78

/-- The thirteen actual poles of the fixed finite toy. -/
def toyD : ℤ[X] :=
  ∏ b : Fin 13, (X + C ((toyPole b : ℤ) ^ 2))

/-- Integer monic division, before the moment functional is applied. -/
def toyQ (n : ℕ) : ℤ[X] := (toyW * X ^ n) /ₘ toyD

theorem toyW_monic : toyW.Monic :=
  (Polynomial.monic_X_add_C (169 : ℤ)).pow 78

theorem toyD_monic : toyD.Monic := by
  exact Polynomial.monic_prod_of_monic Finset.univ
    (fun b : Fin 13 => (X + C ((toyPole b : ℤ) ^ 2)))
    (fun b _ => Polynomial.monic_X_add_C _)

theorem toyW_natDegree : toyW.natDegree = 78 :=
  Polynomial.natDegree_pow_X_add_C 78 (169 : ℤ)

theorem toyD_natDegree : toyD.natDegree = 13 := by
  have hdeg : ∀ b : Fin 13,
      (X + C ((toyPole b : ℤ) ^ 2) : ℤ[X]).natDegree = 1 := by
    intro b
    simpa only [pow_one] using
      Polynomial.natDegree_pow_X_add_C 1 ((toyPole b : ℤ) ^ 2)
  change (∏ b : Fin 13, (X + C ((toyPole b : ℤ) ^ 2))).natDegree = 13
  rw [Polynomial.natDegree_prod_of_monic Finset.univ
    (fun b : Fin 13 => (X + C ((toyPole b : ℤ) ^ 2) : ℤ[X]))
    (fun b _ => Polynomial.monic_X_add_C ((toyPole b : ℤ) ^ 2))]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem toyQ_natDegree (n : ℕ) : (toyQ n).natDegree = 65 + n := by
  unfold toyQ
  rw [Polynomial.natDegree_divByMonic _ toyD_monic,
    toyW_monic.natDegree_mul (Polynomial.monic_X.pow n),
    toyW_natDegree, Polynomial.natDegree_X_pow, toyD_natDegree] <;> omega

theorem toyQ_natDegree_le_eighty_nine (n : ℕ) (hn : n ≤ 24) :
    (toyQ n).natDegree ≤ 89 := by
  rw [toyQ_natDegree]
  omega

private theorem toyPole_square_map_mod169 (b : Fin 13) :
    (Int.castRingHom (ZMod 169)) ((toyPole b : ℤ) ^ 2) = 0 := by
  change (((toyPole b : ℤ) ^ 2 : ℤ) : ZMod 169) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 169).mpr
  refine ⟨((b.val + 2 : ℕ) : ℤ) ^ 2, ?_⟩
  simp only [toyPole, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem toyW_map_mod169 :
    toyW.map (Int.castRingHom (ZMod 169)) = (X : (ZMod 169)[X]) ^ 78 := by
  have h169 : (Int.castRingHom (ZMod 169)) (169 : ℤ) = 0 := by decide
  change ((X + C (169 : ℤ)) ^ 78).map (Int.castRingHom (ZMod 169)) = _
  rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, h169, Polynomial.C_0, add_zero]

theorem toyD_map_mod169 :
    toyD.map (Int.castRingHom (ZMod 169)) = (X : (ZMod 169)[X]) ^ 13 := by
  change (∏ b : Fin 13, (X + C ((toyPole b : ℤ) ^ 2))).map
    (Int.castRingHom (ZMod 169)) = _
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    toyPole_square_map_mod169, Polynomial.C_0, add_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Reduction modulo 169 commutes with the actual monic quotient. -/
theorem toyQ_map_mod169 (n : ℕ) :
    (toyQ n).map (Int.castRingHom (ZMod 169)) =
      (X : (ZMod 169)[X]) ^ (65 + n) := by
  change ((toyW * X ^ n) /ₘ toyD).map (Int.castRingHom (ZMod 169)) = _
  rw [Polynomial.map_divByMonic (Int.castRingHom (ZMod 169)) toyD_monic,
    Polynomial.map_mul, toyW_map_mod169, Polynomial.map_pow, Polynomial.map_X,
    toyD_map_mod169]
  have hfactor : (X : (ZMod 169)[X]) ^ 78 * X ^ n = X ^ 13 * X ^ (65 + n) := by
    calc
      (X : (ZMod 169)[X]) ^ 78 * X ^ n = X ^ (78 + n) := (pow_add _ _ _).symm
      _ = X ^ (13 + (65 + n)) := by congr 1 <;> omega
      _ = X ^ 13 * X ^ (65 + n) := pow_add _ _ _
  rw [hfactor]
  exact Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X.pow 13)

theorem toyQ_correction_map_mod169 (n : ℕ) :
    (toyQ n - X ^ (65 + n)).map (Int.castRingHom (ZMod 169)) = 0 := by
  rw [Polynomial.map_sub, toyQ_map_mod169, Polynomial.map_pow,
    Polynomial.map_X, sub_self]

/-- Every coefficient of the actual quotient correction is divisible by 169. -/
theorem toyQ_correction_coeff_dvd (n e : ℕ) :
    (169 : ℤ) ∣ (toyQ n - X ^ (65 + n)).coeff e := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 169).mp
  change (Int.castRingHom (ZMod 169)) ((toyQ n - X ^ (65 + n)).coeff e) = 0
  have hc := congrArg (fun P : (ZMod 169)[X] => P.coeff e)
    (toyQ_correction_map_mod169 n)
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using hc

/-- The original quotient has the exact integral correction required by
the moment argument. No Bernoulli or valuation premise is used. -/
theorem toyQ_eq_monomial_add169 (n : ℕ) :
    ∃ S : ℤ[X], toyQ n = X ^ (65 + n) + C 169 * S := by
  have hdiv : C (169 : ℤ) ∣ toyQ n - X ^ (65 + n) :=
    (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr (toyQ_correction_coeff_dvd n)
  obtain ⟨S, hS⟩ := hdiv
  refine ⟨S, ?_⟩
  calc
    toyQ n = (toyQ n - X ^ (65 + n)) + X ^ (65 + n) :=
      (sub_add_cancel _ _).symm
    _ = X ^ (65 + n) + C 169 * S := by rw [hS, add_comm]

end AttackOnZeta.Zeta7ToyPolynomialQuotient
