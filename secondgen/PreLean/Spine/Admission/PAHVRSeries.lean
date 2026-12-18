import PreLean.Spine.Admission.PAHVRGerm
import PreLean.Spine.Admission.PArithmetic

/-!
# Dirichlet series of the principal AHVR tangent

Each shifted moment converges on Re(s) > -2. Removing its zero term
aligns the prime-power index with the GP atom numbered one lower.
-/

namespace Secondgen.Admission

open AHVR.PrimeReconstruction

/-- Weighting the GP coefficients by von Mangoldt gives the response to
the principal AHVR moment direction on the common half-plane. -/
theorem ahvr_hasSum (I : Finset Index) (p : Poly) (s : ℂ) (hs : -2 < s.re) :
    HasSum (fun n : ℕ => mangoldtBeta I p n / (((n + 1 : ℕ) : ℂ) ^ s))
      (PFunctional I p (ahvrTangent s)) := by
  simp only [mangoldtBeta, beta, Finset.mul_sum, Finset.sum_div, PFunctional]
  apply hasSum_sum
  intro i _
  have hm := hasSum_primePowerMoment (1 : DirichletCharacter ℂ 1) i.2
    (ahvr_shift_re s hs i)
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero] at hm
  unfold ahvrTangent
  refine ((hm.mul_left ((-1 : ℂ) ^ i.2)).mul_left (gradient p i)).congr_fun ?_
  intro n
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hw := shifted_term i.1 i.2 0 n
  rw [pow_zero, mul_one, LSeries.term_of_ne_zero (Nat.succ_ne_zero n)] at hw
  have ht : twistCoeff (1 : DirichletCharacter ℂ 1) (n + 1) =
      (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) := by
    rw [twistCoeff, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  rw [hw, LSeries.term_of_ne_zero (Nat.succ_ne_zero n), logWeightedCoeff, ht,
    Complex.cpow_add _ _ hn]
  simp only [Nat.succ_eq_add_one, Nat.add_zero, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end Secondgen.Admission
