import PreLean.Spine.Admission.PAHVRBinomialTest
import PreLean.Spine.Admission.PAHVRProduct

/-!
# Products in the finite binomial response

At finite input both terms of the product rule contribute. For a relation
the second term disappears in the limit, and a nonzero evaluated gradient
allows recovery of the multiplier's value by a quotient.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem ahvrFiniteBinomial_mul (X : ℕ → Index → ℂ) (I : Finset Index) (A p : Poly) (N : ℕ) :
    ahvrFiniteBinomial X I (A * p) N =
      MvPolynomial.aeval (X N) A * ahvrFiniteBinomial X I p N +
      MvPolynomial.aeval (X N) p * ahvrFiniteBinomial X I A N := by
  unfold ahvrFiniteBinomial
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
  ring

section

variable {X : ℕ → Index → ℂ}
  (hX : ∀ i, Tendsto (fun N : ℕ => (2 : ℝ) ^ N * ‖X N i - zetaJet i‖) atTop (𝓝 0))

include hX

theorem ahvrFiniteBinomial_mul_limit_of_accuracy (I : Finset Index) (A p : Poly)
    (hp : Relation p) :
    Tendsto (fun N => ahvrFiniteBinomial X I (A * p) N -
      evalP A * ahvrFiniteBinomial X I p N) atTop (𝓝 0) := by
  have ht := (ahvrFiniteBinomial_error hX I (A * p)).sub
    ((ahvrFiniteBinomial_error hX I p).const_mul (evalP A))
  rw [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  rw [ahvrBinomial_mul_of_relation I A p hp N]
  ring

theorem ahvrFiniteBinomial_norm_atTop (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    Tendsto (fun N => ‖ahvrFiniteBinomial X I p N‖) atTop atTop := by
  have he := (ahvrFiniteBinomial_error hX I p).norm
  rw [norm_zero] at he
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [(ahvrBinomial_norm_atTop I p hg).eventually_ge_atTop (b + 1),
    he.eventually (gt_mem_nhds zero_lt_one)] with N hbig herr
  change ‖ahvrFiniteBinomial X I p N - ahvrBinomial I p N‖ < 1 at herr
  have h := norm_sub_le (ahvrFiniteBinomial X I p N)
    (ahvrFiniteBinomial X I p N - ahvrBinomial I p N)
  rw [sub_sub_cancel] at h
  linarith

theorem ahvrFiniteBinomial_mul_ratio_of_accuracy (I : Finset Index) (A p : Poly)
    (hp : Relation p) (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    Tendsto (fun N => ahvrFiniteBinomial X I (A * p) N / ahvrFiniteBinomial X I p N)
      atTop (𝓝 (evalP A)) := by
  have hd := ahvrFiniteBinomial_norm_atTop hX I p hg
  have he : Tendsto (fun N => (ahvrFiniteBinomial X I (A * p) N -
      evalP A * ahvrFiniteBinomial X I p N) / ahvrFiniteBinomial X I p N)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div] using
      (ahvrFiniteBinomial_mul_limit_of_accuracy hX I A p hp).norm.div_atTop hd
  have ht := he.add_const (evalP A)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually_gt_atTop 0] with N hN
  rw [sub_div, mul_div_cancel_right₀ _ (norm_pos_iff.mp hN), sub_add_cancel]

end

theorem ahvrFiniteBinomial_mul_limit (I : Finset Index) (A p : Poly) (hp : Relation p) :
    Tendsto (fun N => ahvrFiniteBinomial ahvrExplicitInput I (A * p) N -
      evalP A * ahvrFiniteBinomial ahvrExplicitInput I p N) atTop (𝓝 0) :=
  ahvrFiniteBinomial_mul_limit_of_accuracy ahvrExplicitInput_accuracy I A p hp

theorem ahvrFiniteBinomial_mul_ratio (I : Finset Index) (A p : Poly)
    (hp : Relation p) (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    Tendsto (fun N => ahvrFiniteBinomial ahvrExplicitInput I (A * p) N /
      ahvrFiniteBinomial ahvrExplicitInput I p N) atTop (𝓝 (evalP A)) :=
  ahvrFiniteBinomial_mul_ratio_of_accuracy ahvrExplicitInput_accuracy I A p hp hg

end Secondgen.Admission
