import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSectors
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Why the fixed family needs genuine extra input

Two elementary factors give an entire function with reflected zeros and
an absolutely convergent reciprocal Dirichlet series to the right of one.
It has zeros at 1/4 and 3/4. It is an example for the abstract analytic
assumptions only. No arithmetic family membership is asserted.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

private def binFactor (a s : ℂ) : ℂ := 1 - (2:ℂ) ^ (a-s)

private theorem binFactor_small {a s : ℂ} (ha : a.re < s.re) :
    ‖(2:ℂ) ^ (a-s)‖ < 1 := by
  have he : ‖(2:ℂ) ^ (a-s)‖ = (2:ℝ) ^ (a-s).re := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) (a-s)
  rw [he, Complex.sub_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr ha)

private theorem binFactor_ne {a s : ℂ} (ha : a.re < s.re) : binFactor a s ≠ 0 := by
  intro h
  have hh := binFactor_small ha
  rw [← sub_eq_zero.mp h, norm_one] at hh
  exact lt_irrefl _ hh

private theorem binFactor_diff (a : ℂ) : Differentiable ℂ (binFactor a) := by
  intro s
  have hh : DifferentiableAt ℂ (fun z : ℂ => a-z) s :=
    (differentiableAt_const a).sub differentiableAt_id
  exact (differentiableAt_const _).sub (hh.const_cpow (Or.inl (by norm_num : (2:ℂ) ≠ 0)))

private theorem binFactor_series {a : ℂ} (ha : a.re < 1) :
    HasInverseSeries (binFactor a) := by
  let p : ℕ → ℕ := fun k => 2^k
  let b : ℕ → ℂ := fun k => ((2:ℂ)^a)^k
  have hi : Function.Injective p := Nat.pow_right_injective (by decide : (2:ℕ) ≤ 2)
  let f := Function.extend p b (0 : ℕ → ℂ)
  refine ⟨f, fun s hs => ?_⟩
  have hout : ∀ n ∉ Set.range p, LSeries.term f s n = 0 := by
    intro n hn
    have hz : f n = 0 := Function.extend_apply' b (0 : ℕ → ℂ) n hn
    simp [LSeries.term_def, hz]
  unfold LSeriesHasSum
  apply (hi.hasSum_iff hout).mp
  refine (hasSum_geometric_of_norm_lt_one (binFactor_small (ha.trans hs))).congr_fun ?_
  intro k
  have hn : p k ≠ 0 := pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)
  rw [Function.comp_apply, LSeries.term_of_ne_zero hn, show f (p k) = b k from
    hi.extend_apply b 0 k]
  have hp : ((p k : ℕ) : ℂ) ^ s = ((2:ℂ)^s)^k := by
    unfold p
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Nat.cast_ofNat]
  unfold b
  rw [hp, Complex.cpow_sub a s (by norm_num : (2:ℂ) ≠ 0), div_pow]

def pairedFactor (s : ℂ) : ℂ := binFactor (3/4) s * binFactor (1/4) s

theorem pairedFactor_entire : Differentiable ℂ pairedFactor :=
  (binFactor_diff (3/4)).mul (binFactor_diff (1/4))

theorem pairedFactor_regular : RegularRight pairedFactor := by
  have ha : (3/4 : ℂ).re < 1 := by norm_num
  have hb : (1/4 : ℂ).re < 1 := by norm_num
  exact ⟨(binFactor_series ha).mul (binFactor_series hb),
    fun _ hs => mul_ne_zero (binFactor_ne (ha.trans hs)) (binFactor_ne (hb.trans hs)),
    fun z _ _ => pairedFactor_entire z⟩

theorem pairedFactor_nontrivial : pairedFactor (7/8) ≠ 0 :=
  mul_ne_zero (binFactor_ne (by norm_num : (3/4:ℂ).re < (7/8:ℂ).re))
    (binFactor_ne (by norm_num : (1/4:ℂ).re < (7/8:ℂ).re))

theorem pairedFactor_reflected (s : ℂ) : pairedFactor (1-s) = 0 ↔ pairedFactor s = 0 := by
  rw [pairedFactor, pairedFactor, mul_eq_zero, mul_eq_zero]
  unfold binFactor
  rw [show (3:ℂ)/4 - (1-s) = -(1/4-s) by ring,
      show (1:ℂ)/4 - (1-s) = -(3/4-s) by ring,
      Complex.cpow_neg, Complex.cpow_neg]
  have hi (x : ℂ) : 1 = x⁻¹ ↔ 1 = x := by rw [eq_comm, inv_eq_one, eq_comm]
  simp only [sub_eq_zero, hi]
  exact or_comm

theorem pairedFactor_zero : pairedFactor (3/4) = 0 := by
  simp [pairedFactor, binFactor]

theorem pairedFactor_obstruction : ¬ AfterRemoval pairedFactor := by
  intro h
  exact h.right pairedFactor_regular (by norm_num : 1/2 < (3/4:ℂ).re)
    (by norm_num) pairedFactor_zero

/-- Literal Dirichlet GRH and strip holomorphy together still permit
an abstract extra sector with zeros away from the critical line. -/
theorem extra_sector_obstruction :
    ¬ (∀ s : ℂ, CharacterZero s ∨
      (0 < s.re ∧ s.re < 1 ∧ pairedFactor s = 0) → s.re = (1:ℝ)/2) := by
  intro h
  have hh := h (3/4) (Or.inr ⟨by norm_num, by norm_num, pairedFactor_zero⟩)
  norm_num at hh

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

end Secondgen.Admission.OddURH

end
