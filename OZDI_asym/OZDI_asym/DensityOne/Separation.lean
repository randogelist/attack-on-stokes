import OZDI_asym.DensityOne.Prefix
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A positive coefficient margin for a fixed finite family

The common prefix gives an injective map between two finite products of
complex numbers. Its inverse on the image is bounded. Both the prefix and
the margin may depend on the entire input family.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

variable {ι : Type*} [Fintype ι]

/-- Evaluate a single Dirichlet coefficient of a polynomial combination. -/
theorem coefficients_combination (P : ι → Test) (a : ι → ℂ) (n : ℕ) :
    coefficients (∑ j, a j • P j) n = ∑ j, a j * coefficients (P j) n := by
  let ev : ArithmeticFunction ℂ →+ ℂ :=
    { toFun := fun f => f n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev ((MvPolynomial.aeval jetAF : Test →ₐ[ℂ] ArithmeticFunction ℂ)
    (∑ j, a j • P j)) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact congrArg ev (map_smul
    (MvPolynomial.aeval jetAF : Test →ₐ[ℂ] ArithmeticFunction ℂ) (a j) (P j))

private def prefixMap (P : ι → Test) (K : ℕ) : (ι → ℂ) →ₗ[ℂ] (Fin K → ℂ) where
  toFun := fun a k => ∑ j, a j * coefficients (P j) (k.val + 1)
  map_add' := by
    intro a b
    funext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- All rows with at least one unit-modulus entry have some coefficient
in a fixed prefix bounded away from zero by the same positive constant. -/
theorem exists_uniform_prefix_margin (P : ι → Test) (hP : LinearIndependent ℂ P) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ a : ι → ℂ, (∃ i, ‖a i‖ = 1) →
      ∃ n < K, δ ≤ ‖∑ j, a j * coefficients (P j) (n + 1)‖ := by
  obtain ⟨K, hK⟩ := exists_uniform_prefix P hP
  let f := prefixMap P K
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    obtain ⟨n, hn, hval⟩ := hK (a - b) (sub_ne_zero.mpr hne)
    apply hval
    rw [coefficients_combination]
    have hz : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact congrFun hz ⟨n, hn⟩
  obtain ⟨C, hC, hbound⟩ := f.injective_iff_antilipschitz.mp hinj
  have hc : 0 < (C : ℝ) := NNReal.coe_pos.mpr hC
  have hd : 0 < 1 / (C : ℝ) := div_pos one_pos hc
  refine ⟨K, 1 / (C : ℝ), hd, ?_⟩
  rintro a ⟨i, hi⟩
  have ha : 1 ≤ ‖a‖ := hi.symm.le.trans (norm_le_pi_norm a i)
  have hb : ‖a‖ ≤ (C : ℝ) * ‖f a‖ := by
    simpa only [map_zero, dist_zero_right] using hbound.le_mul_dist a 0
  have hlarge : 1 / (C : ℝ) ≤ ‖f a‖ := by
    apply (div_le_iff₀ hc).mpr
    rw [mul_comm]
    exact ha.trans hb
  by_contra hnone
  apply (not_lt_of_ge hlarge)
  apply (pi_norm_lt_iff hd).mpr
  intro n
  exact lt_of_not_ge (fun h => hnone ⟨n.val, n.isLt, h⟩)

end Secondgen.Admission.OZDIAsym.DensityOne

end
