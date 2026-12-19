import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHDedekind
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHScope

/-! A literal application to every degree-one number field, including ℚ. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter NumberField Ideal

theorem ideals_degree_one {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 K) // absNorm I = n} = 1 := by
  let J := Ideal.span {(n : 𝓞 K)}
  have hj : absNorm J = n := by
    unfold J
    rw [absNorm_span_natCast, RingOfIntegers.rank, hd, pow_one]
  have he (I : Ideal (𝓞 K)) (hi : absNorm I = n) : J = I := by
    have hl := span_singleton_absNorm_le I
    rw [hi] at hl
    obtain ⟨A,ha⟩ := Ideal.dvd_iff_le.mpr (show J ≤ I from hl)
    have h : n * absNorm A = n * 1 := by
      rw [← hi, ← map_mul, ← ha, hj, hi, mul_one]
    have ha1 : A = 1 := (absNorm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero hn) h)).trans Ideal.one_eq_top.symm
    rw [ha,ha1,mul_one]
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun A B => ?_⟩, ⟨⟨J,hj⟩⟩⟩
  exact Subtype.ext ((he A.val A.property).symm.trans (he B.val B.property))

theorem dedekind_degree_one {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s = riemannZeta s := by
  unfold NumberField.dedekindZeta
  rw [← LSeries_one_eq_riemannZeta hs]
  refine LSeries_congr ?_ s
  intro n hn
  rw [ideals_degree_one hd hn, Nat.cast_one, Pi.one_apply]

theorem field_line_degree_one {K : Type} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) : FieldLine K := by
  apply field_line_of_sparse_product (CharacterProduct.atom (1 : DirichletCharacter ℂ 1))
  rw [DirichletCharacter.LFunction_modOne_eq]
  refine (Eventually.of_forall ?_).frequently
  intro j
  apply dedekind_degree_one hd
  simp
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem field_line_rat : FieldLine ℚ := field_line_degree_one (by simp)

#print axioms New.grh
#print axioms literal_primitive
#print axioms DirichletPart.regular
#print axioms inverse_eq_of_frequent
#print axioms right_of_sparse_dirichlet
#print axioms right_of_residual_mass
#print axioms right_of_residual_panels
#print axioms universal_iff_remaining
#print axioms universal_of_dirichlet_and_residual
#print axioms universal_of_sparse_products
#print axioms pairedFactor_entire
#print axioms pairedFactor_regular
#print axioms pairedFactor_nontrivial
#print axioms pairedFactor_reflected
#print axioms pairedFactor_obstruction
#print axioms extra_sector_obstruction
#print axioms direct_series_of_sparse
#print axioms Continues.unique
#print axioms DirichletPart.strip
#print axioms field_line_of_sparse
#print axioms field_line_of_sparse_product
#print axioms ideals_degree_one
#print axioms dedekind_degree_one
#print axioms field_line_degree_one
#print axioms field_line_rat

end Secondgen.Admission.OddURH

end
