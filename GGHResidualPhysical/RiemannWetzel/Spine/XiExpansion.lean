import RiemannWetzel.Spine.XiLimit

/-!
The strip makes a single evaluation, z = 1, sufficient to recover
summability from convergence along disks. Then the unordered product is
well defined and has the same limit as the disk products.
-/
noncomputable section
namespace RiemannWetzel.XiZeros
open Filter Set
open scoped Topology Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem cut_cofinal : Tendsto cut atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro R S h i hi
    exact mem_cut.mpr ((mem_cut.mp hi).trans h)
  · intro i
    exact ⟨‖w i‖, mem_cut.mpr le_rfl⟩

/-- Since |Re w| ≤ 1/2, the real part of 1 - w² is at least |w|² + 1/2. -/
theorem atom_lower (i : Occ) :
    1 + (‖w i‖ ^ 2)⁻¹ / 2 ≤ ‖atom i 1‖ := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (w_ne i))
  have hl : ‖w i‖ ^ 2 + 1/2 ≤ ‖1 - (w i)^2‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    obtain ⟨ha,hb⟩ := abs_le.mp (w_strip i)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      pow_two, Complex.mul_re]
    nlinarith
  have he : atom i 1 = ((w i)^2 - 1) / (w i)^2 := by
    rw [atom, one_pow, sub_div, div_self (pow_ne_zero _ (w_ne i))]
  rw [he, norm_div, norm_sub_rev, norm_pow, le_div_iff₀ hp]
  refine le_trans (le_of_eq ?_) hl
  rw [add_mul, one_mul, div_mul_eq_mul_div, inv_mul_cancel₀ hp.ne']

theorem section_lower (S : Finset Occ) :
    1 + (∑ i ∈ S, (‖w i‖ ^ 2)⁻¹) / 2 ≤ ‖sectionProd S 1‖ := by
  induction S using Finset.induction_on with
  | empty => simp [sectionProd]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, sectionProd, Finset.prod_insert hi, norm_mul]
    have hn : 0 ≤ ∑ j ∈ S, (‖w j‖ ^ 2)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have hu := mul_le_mul (atom_lower i) ih (by positivity) (norm_nonneg _)
    exact le_trans (by nlinarith only [mul_nonneg (inv_nonneg.mpr (sq_nonneg ‖w i‖)) hn]) hu

theorem reciprocal_sum : Summable (fun i : Occ => (‖w i‖ ^ 2)⁻¹) := by
  let C := ‖centered 1 / xi half‖ + 1
  have hb : ∀ᶠ R in atTop, ‖poly R 1‖ < C :=
    (cut_limit 1).norm.eventually (gt_mem_nhds (lt_add_one _))
  refine summable_of_sum_le (c := 2*C) ?_ ?_
  · exact fun i => inv_nonneg.mpr (sq_nonneg ‖w i‖)
  intro S
  obtain ⟨R,hr,hs⟩ := (hb.and (cut_cofinal.eventually (eventually_ge_atTop S))).exists
  have ht := section_lower (cut R)
  have hu : (∑ i ∈ S, (‖w i‖ ^ 2)⁻¹) ≤ ∑ i ∈ cut R, (‖w i‖ ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  change ‖sectionProd (cut R) 1‖ < C at hr
  linarith

theorem paired_product (z : ℂ) : xi (half + z) = xi half * pairedFactors w z := by
  have hs : Summable (fun i : Occ => ‖-(z^2 / (w i)^2)‖) := by
    -- Take norms before rewriting the resulting real quotient.
    simp only [norm_neg, norm_div, norm_pow]
    simp only [div_eq_mul_inv]
    exact reciprocal_sum.mul_left (‖z‖^2)
  have hprod : Multipliable (fun i => atom i z) := by
    simpa only [atom, sub_eq_add_neg] using
      (multipliable_one_add_of_summable (f := fun i : Occ => -(z^2 / (w i)^2)) hs)
  have hp : Tendsto (fun S : Finset Occ => sectionProd S z) atTop (𝓝 (pairedFactors w z)) :=
    hprod.hasProd
  have he : centered z / xi half = pairedFactors w z :=
    tendsto_nhds_unique (cut_limit z) (hp.comp cut_cofinal)
  rw [mul_comm]
  exact (div_eq_iff xi_half_ne).mp he

/-- There is a single spectrum of actual occurrences, with its factorization. -/
theorem exists_xiExpansion : ∃ D : Spectrum, D.XiExpansion :=
  realize (infinite_of_product paired_product) reciprocal_sum paired_product

end RiemannWetzel.XiZeros
end
