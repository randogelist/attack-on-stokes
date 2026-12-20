import CXFourthConverse.Analytic.Spine.Occurrence
import CXFourthConverse.Analytic.Spine.XiValues
import RiemannHypothesis.Xi.UnconditionalLagariasEquivalence

/-!
Two evaluations of the canonical product. Only the indexed finite products
are compared term by term. The limiting argument never divides by a product.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open OverflowResidueRH Filter
open scoped Topology

private abbrev Occ := EntireXiPullbackZeroOccurrence
private abbrev loc := entireXiPullbackZeroOccurrenceLoc
private abbrev ord := entireXiPullbackOriginMultiplicity

private def axis (u : ℝ) : ℂ := -(u : ℂ) * Complex.I

private theorem axis_sq (u : ℝ) : ‖axis u‖^2 = u^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [axis, pow_two]

private theorem factor_sq (z : ℂ) (hz : z ≠ 0) (hi : z.im = 0) (u : ℝ) :
    ‖hadamardGenus1Factor z (axis u)‖^2 = (z.re^2 + u^2) / ‖z‖^2 := by
  have he : (axis u / z).re = 0 := by
    rw [Complex.div_re]
    simp [axis, hi]
  have hsub : 1 - axis u / z = (z - axis u) / z := by
    rw [sub_div, div_self hz]
  have hsq : ‖z - axis u‖^2 = z.re^2 + u^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [axis, hi, pow_two]
  rw [hadamardGenus1Factor, norm_mul, Complex.norm_exp, he, Real.exp_zero,
    mul_one, hsub, norm_div, div_pow, hsq]

private theorem factor_ratio (hrh : _root_.RiemannHypothesis) (i : Occ) :
    ‖hadamardGenus1Factor (loc i) (axis (3/2))‖^2 =
      (1+2*occWeight i) * ‖hadamardGenus1Factor (loc i) (axis (1/2))‖^2 := by
  have hi := riemannHypothesis_iff_entireXiPullback_zeros_real.mp hrh _
    (entireXiPullbackZeroOccurrenceLoc_is_zero i)
  have hz := entireXiPullbackZeroOccurrenceLoc_ne_zero i
  rw [factor_sq _ hz hi, factor_sq _ hz hi, ← mul_div_assoc]
  congr 1
  simp only [occWeight, loc]
  have hp : 0 < (entireXiPullbackZeroOccurrenceLoc i).re^2 + 1/4 := by positivity
  field_simp <;> ring

private theorem occ_nonneg (i : Occ) : 0 ≤ occWeight i := by
  unfold occWeight
  positivity

private theorem partial_compare (hrh : _root_.RiemannHypothesis) (F : Finset Occ) :
    (1+2*∑ i ∈ F, occWeight i) *
        ‖indexedFiniteHadamardProduct loc F (axis (1/2))‖^2 ≤
      ‖indexedFiniteHadamardProduct loc F (axis (3/2))‖^2 := by
  classical
  unfold indexedFiniteHadamardProduct
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      norm_mul, norm_mul, mul_pow, mul_pow, factor_ratio hrh i]
    have hs : 0 ≤ ∑ j ∈ F, occWeight j := Finset.sum_nonneg fun j _ => occ_nonneg j
    have hw : 1+2*(occWeight i + ∑ j ∈ F, occWeight j) ≤
        (1+2*occWeight i) * (1+2*∑ j ∈ F, occWeight j) := by
      linarith only [mul_nonneg (occ_nonneg i) hs]
    have hp : 0 ≤ 1+2*occWeight i := by have := occ_nonneg i; positivity
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
    have ht := mul_le_mul_of_nonneg_left ih
      (mul_nonneg hp (sq_nonneg ‖hadamardGenus1Factor (loc i) (axis (1/2))‖))
    linarith only [ht]

private def approxXi (c : ℂ) (u : ℝ) (F : Finset Occ) : ℂ :=
  c * ((axis u)^ord * indexedFiniteHadamardProduct loc F (axis u))

private theorem approxXi_limit (c : ℂ)
    (hc : ∀ z, EntireXiPullback z = c * entireXiPullbackCanonicalProduct z) (u : ℝ) :
    Tendsto (approxXi c u) atTop (𝓝 (EntireXiPullback (axis u))) := by
  rw [hc]
  have hp := entireXiPullbackCanonicalZeroDistributionFromTheta
    |>.toHadamardZeroInvSqSummability |>.indexedFiniteProduct_tendsto (axis u)
  exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hp)

private theorem partial_xi (hrh : _root_.RiemannHypothesis) (c : ℂ) (F : Finset Occ) :
    (9:ℝ)^ord * (1+2*∑ i ∈ F, occWeight i) * ‖approxXi c (1/2) F‖^2 ≤
      ‖approxXi c (3/2) F‖^2 := by
  have haux (u : ℝ) : ‖approxXi c u F‖^2 =
      ‖c‖^2 * ((u^2)^ord * ‖indexedFiniteHadamardProduct loc F (axis u)‖^2) := by
    rw [approxXi, norm_mul, norm_mul, mul_pow, mul_pow, norm_pow,
      ← pow_mul, Nat.mul_comm ord 2, pow_mul, axis_sq]
  rw [haux, haux, show ((3:ℝ)/2)^2 = 9*((1:ℝ)/2)^2 by norm_num, mul_pow]
  have ht := mul_le_mul_of_nonneg_left (partial_compare hrh F)
    (show 0 ≤ ‖c‖^2 * (9^ord * (((1:ℝ)/2)^2)^ord) by positivity)
  linarith only [ht]

/-- Works for every finite subset, without any condition on its ordering. -/
theorem finite_xi_ratio (hrh : _root_.RiemannHypothesis) (S : Finset Occ) :
    (9:ℝ)^ord * (1+2*∑ i ∈ S, occWeight i) < 11/10 := by
  obtain ⟨c, _, hc⟩ := entireXiPullback_exists_constant_factorization_unconditional
  have hl := (approxXi_limit c hc (1/2)).norm.pow 2
  have hu := (approxXi_limit c hc (3/2)).norm.pow 2
  have h : (9:ℝ)^ord * (1+2*∑ i ∈ S, occWeight i) *
      ‖EntireXiPullback (axis (1/2))‖^2 ≤ ‖EntireXiPullback (axis (3/2))‖^2 := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hl) hu ?_
    filter_upwards [eventually_ge_atTop S] with F hF
    have hs : (∑ i ∈ S, occWeight i) ≤ ∑ i ∈ F, occWeight i :=
      Finset.sum_le_sum_of_subset_of_nonneg hF (fun i _ _ => occ_nonneg i)
    refine le_trans ?_ (partial_xi hrh c F)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity)) (sq_nonneg _)
  have ha : EntireXiPullback (axis (1/2)) = entireRiemannXi 1 := by
    unfold EntireXiPullback
    congr 1
    apply Complex.ext <;>
      norm_num [axis, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hb : EntireXiPullback (axis (3/2)) = entireRiemannXi 2 := by
    unfold EntireXiPullback
    congr 1
    apply Complex.ext <;>
      norm_num [axis, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [ha, hb] at h
  exact lt_of_mul_lt_mul_right (h.trans_lt xi_ratio_lt) (sq_nonneg _)

/-- The origin would already cost a factor nine. -/
theorem no_origin_of_rh (hrh : _root_.RiemannHypothesis) :
    EntireXiPullback 0 ≠ 0 := by
  intro h
  have hm : ord ≠ 0 := entireXiPullbackOriginMultiplicity_ne_zero_iff.mpr h
  have he := finite_xi_ratio hrh ∅
  rw [Finset.sum_empty] at he
  have h9 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9)
    (show 1 ≤ ord from Nat.pos_of_ne_zero hm)
  rw [pow_one] at h9
  linarith only [he, h9]

theorem xi_mass_of_rh (hrh : _root_.RiemannHypothesis) : XiMass := by
  have h0 := no_origin_of_rh hrh
  have hm : ord = 0 := by
    by_contra ht
    exact h0 (entireXiPullbackOriginMultiplicity_ne_zero_iff.mp ht)
  apply box_of_occurrences hrh h0
  intro F
  have he := finite_xi_ratio hrh F
  rw [hm, pow_zero] at he
  linarith only [he]

#print axioms finite_xi_ratio
#print axioms xi_mass_of_rh

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
