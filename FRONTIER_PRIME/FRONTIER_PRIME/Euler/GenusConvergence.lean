import FRONTIER_PRIME.Expanded
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-! A summable inverse-square majorant suffices for the genus-one product.
The finite sets run through arbitrary indices, including repeated zeros. -/
namespace FrontierPrime.Expanded
open Filter
open scoped Topology
set_option autoImplicit false

private theorem genus_small {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 - w) * Complex.exp w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  rw [show (1 - w) * Complex.exp w - 1 =
    (Complex.exp w - 1 - w) - w * (Complex.exp w - 1) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h := mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hw) (norm_nonneg w)
  linarith only [h, Complex.norm_exp_sub_one_sub_id_le hw]

variable {ι : Type*}

theorem genus_convergence (ρ : ι → ℂ) (hs : Summable (fun i => (‖ρ i‖⁻¹)^2)) :
    TendstoLocallyUniformlyOn
      (fun S : Finset ι => fun z : ℂ => ∏ i ∈ S, genusFactor (ρ i) z)
      (fun z => ∏' i, genusFactor (ρ i) z) atTop Set.univ := by
  let f (i : ι) (z : ℂ) := genusFactor (ρ i) z - 1
  have hp : HasProdLocallyUniformlyOn
      (fun i z => 1 + f i z) (fun z => ∏' i, (1 + f i z)) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ ?_
    intro K _ hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (show ContinuousOn (fun z : ℂ => z) K from continuousOn_id)
    let R := max 1 M
    have hr : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
    have hu := hs.mul_left (R^2)
    refine Summable.hasProdUniformlyOn_one_add (f := f) hK (hu.mul_left 3) ?_ ?_
    · filter_upwards [hu.tendsto_cofinite_zero.eventually_le_const zero_lt_one] with i hi z hz
      have hb : ‖z / ρ i‖^2 ≤ R^2 * (‖ρ i‖⁻¹)^2 := by
        rw [norm_div, div_eq_mul_inv, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg z) ((hM z hz).trans (le_max_right 1 M)) 2)
          (sq_nonneg _)
      have hd : ‖z / ρ i‖ ≤ 1 := by nlinarith only [hb.trans hi]
      exact (genus_small hd).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
    · intro i
      unfold f genusFactor
      fun_prop
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hp
  simpa only [f, add_sub_cancel] using hp

theorem genus_with_exponential (ρ : ι → ℂ) (hs : Summable (fun i => (‖ρ i‖⁻¹)^2))
    (A B : ℂ) :
    TendstoLocallyUniformlyOn
      (fun S : Finset ι => fun z : ℂ =>
        exponential A B z * ∏ i ∈ S, genusFactor (ρ i) z)
      (fun z => exponential A B z * ∏' i, genusFactor (ρ i) z) atTop Set.univ := by
  intro u hu x hx
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hu
  let C := ‖exponential A B x‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have he : Continuous (fun z => ‖exponential A B z‖) := by unfold exponential; fun_prop
  have hv : {z | ‖exponential A B z‖ < C} ∈ 𝓝[Set.univ] x :=
    mem_nhdsWithin_of_mem_nhds ((he.tendsto x) (Iio_mem_nhds (lt_add_one _)))
  obtain ⟨V,hV,h⟩ := genus_convergence ρ hs _ (Metric.dist_mem_uniformity (div_pos hε hC)) x hx
  refine ⟨V ∩ {z | ‖exponential A B z‖ < C}, inter_mem hV hv, ?_⟩
  filter_upwards [h] with S hS y hy
  apply hsub
  change dist (exponential A B y * ∏' i, genusFactor (ρ i) y)
    (exponential A B y * ∏ i ∈ S, genusFactor (ρ i) y) < ε
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  have hdist : dist (∏' i, genusFactor (ρ i) y) (∏ i ∈ S, genusFactor (ρ i) y) < ε / C :=
    hS y hy.1
  rw [dist_eq_norm] at hdist
  exact (mul_le_mul_of_nonneg_right (show ‖exponential A B y‖ ≤ C from le_of_lt hy.2)
    (norm_nonneg _)).trans_lt ((lt_div_iff₀' hC).mp hdist)

end FrontierPrime.Expanded
