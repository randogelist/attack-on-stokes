import RiemannWetzel.Spine.XiZeros

/-!
For each disk, remove exactly the finite set of pairs that meets the disk.
The quotient extends to the plane. On the disk it has no zeros. In particular
the construction uses neither convergence of a product nor a bound for N(T).
-/
noncomputable section
namespace RiemannWetzel.XiZeros
open Filter Set Metric
open scoped Topology Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000

def centered (z : ℂ) : ℂ := xi (half + z)
def atom (i : Occ) (z : ℂ) : ℂ := 1 - z^2 / (w i)^2
def sectionProd (S : Finset Occ) (z : ℂ) : ℂ := ∏ i ∈ S, atom i z
def cut (R : ℝ) : Finset Occ := (finite_le R).toFinset
def poly (R : ℝ) : ℂ → ℂ := sectionProd (cut R)

@[simp] theorem mem_cut {i : Occ} {R : ℝ} : i ∈ cut R ↔ ‖w i‖ ≤ R :=
  (finite_le R).mem_toFinset

@[simp] theorem poly_zero (R : ℝ) : poly R 0 = 1 := by
  simp [poly, sectionProd, atom]

theorem centered_an (z : ℂ) : AnalyticAt ℂ centered z :=
  (xi_analytic (half + z) (mem_univ _)).comp (f := fun t : ℂ => half + t) (by fun_prop)

theorem centered_order (z : ℂ) :
    analyticOrderAt centered z = (analyticOrderNatAt xi (half + z) : ℕ∞) := by
  have hd : HasDerivAt (fun t : ℂ => half + t) 1 z := (hasDerivAt_id' z).const_add half
  change analyticOrderAt (xi ∘ (fun t : ℂ => half + t)) z = _
  rw [analyticOrderAt_comp_of_deriv_ne_zero (f := xi) (g := fun t : ℂ => half + t)
    (z₀ := z) (by fun_prop)
    (show deriv (fun t : ℂ => half + t) z ≠ 0 by rw [hd.deriv]; exact one_ne_zero)]
  exact (Nat.cast_analyticOrderNatAt (xi_order_ne_top _)).symm

theorem atom_zero (i : Occ) (z : ℂ) :
    atom i z = 0 ↔ w i = z ∨ w i = -z := by
  rw [atom, sub_eq_zero, eq_div_iff (pow_ne_zero 2 (w_ne i)), one_mul, sq_eq_sq_iff_eq_or_eq_neg]

theorem atom_an (i : Occ) (z : ℂ) : AnalyticAt ℂ (atom i) z := by
  have h : Differentiable ℂ (atom i) := by unfold atom; fun_prop
  exact Complex.analyticOnNhd_univ_iff_differentiable.mpr h z (mem_univ _)

private theorem atom_order (i : Occ) (z : ℂ) :
    analyticOrderAt (atom i) z = (↑(if w i = z ∨ w i = -z then 1 else 0 : ℕ) : ℕ∞) := by
  by_cases h : w i = z ∨ w i = -z
  · rw [if_pos h, ENat.natCast_one]
    have hn : z ≠ 0 := by
      intro he
      simp only [he, neg_zero, or_self] at h
      exact w_ne i h
    apply (atom_an i z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((atom_zero i z).mpr h)
    have hd : HasDerivAt (atom i) (-(2*z / (w i)^2)) z := by
      have hsq : HasDerivAt (fun t : ℂ => t^2) (2 * z) z := by
        refine ((hasDerivAt_id' z).pow 2).congr_deriv ?_
        norm_num
      exact (hsq.div_const ((w i)^2)).const_sub (1 : ℂ)
    rw [hd.deriv]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hn) (pow_ne_zero 2 (w_ne i)))
  · rw [if_neg h, ENat.natCast_zero]
    exact (atom_an i z).analyticOrderAt_eq_zero.mpr (mt (atom_zero i z).mp h)

private theorem section_order (S : Finset Occ) (z : ℂ) :
    AnalyticAt ℂ (sectionProd S) z ∧
      analyticOrderAt (sectionProd S) z =
        (↑(∑ i ∈ S, if w i = z ∨ w i = -z then 1 else 0 : ℕ) : ℕ∞) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : sectionProd ∅ = fun _ => 1 := by funext u; simp [sectionProd]
    rw [he, Finset.sum_empty, ENat.natCast_zero]
    exact ⟨analyticAt_const, analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)⟩
  | @insert i S hi ih =>
    have he : sectionProd (insert i S) = atom i * sectionProd S := by
      funext u
      simp only [sectionProd, Finset.prod_insert hi, Pi.mul_apply]
    rw [he]
    refine ⟨(atom_an i z).mul ih.1, ?_⟩
    rw [analyticOrderAt_mul (atom_an i z) ih.1, atom_order, ih.2,
      Finset.sum_insert hi, ENat.natCast_add]

theorem poly_an (R : ℝ) (z : ℂ) : AnalyticAt ℂ (poly R) z :=
  (section_order (cut R) z).1

theorem poly_order {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    analyticOrderAt (poly R) z = analyticOrderAt centered z := by
  by_cases h : z = 0
  · subst z
    rw [(poly_an R 0).analyticOrderAt_eq_zero.mpr (by simp)]
    exact ((centered_an 0).analyticOrderAt_eq_zero.mpr (by simpa [centered] using xi_half_ne)).symm
  have he : {i : Occ | w i = z ∨ w i = -z} =
      ↑((cut R).filter (fun i => w i = z ∨ w i = -z)) := by
    ext i
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_cut]
    refine ⟨fun hi => ⟨?_,hi⟩, And.right⟩
    rcases hi with hi | hi
    · rwa [hi]
    · rwa [hi, norm_neg]
  rw [poly, (section_order _ _).2, centered_order, ← (fiber z h).2, he,
    Set.ncard_coe_finset, ← Finset.sum_filter]
  simp

theorem poly_ne_outside {R : ℝ} {z : ℂ} (hz : R < ‖z‖) : poly R z ≠ 0 := by
  unfold poly sectionProd
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi h
  have hle := mem_cut.mp hi
  rcases (atom_zero i z).mp h with h | h
  · rw [h] at hle
    exact hz.not_ge hle
  · rw [h, norm_neg] at hle
    exact hz.not_ge hle

def residual (R : ℝ) : ℂ → ℂ := toMeromorphicNFOn (centered / poly R) univ

private theorem quotient_meromorphic (R : ℝ) : MeromorphicOn (centered / poly R) univ :=
  fun z _ => (centered_an z).meromorphicAt.div (poly_an R z).meromorphicAt

theorem residual_eq_div {R : ℝ} {z : ℂ} (hz : poly R z ≠ 0) :
    residual R z = centered z / poly R z := by
  have ha : AnalyticAt ℂ (centered / poly R) z := (centered_an z).div (poly_an R z) hz
  rw [residual, toMeromorphicNFOn_eq_toMeromorphicNFAt (quotient_meromorphic R) (mem_univ z),
    toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt, Pi.div_apply]

theorem residual_zero (R : ℝ) : residual R 0 = xi half := by
  rw [residual_eq_div (by simp : poly R 0 ≠ 0), poly_zero, div_one, centered, add_zero]

private theorem residual_order {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    meromorphicOrderAt (residual R) z = 0 := by
  rw [residual, meromorphicOrderAt_toMeromorphicNFOn (quotient_meromorphic R) (mem_univ z),
    meromorphicOrderAt_div (centered_an z).meromorphicAt (poly_an R z).meromorphicAt,
    (centered_an z).meromorphicOrderAt_eq, (poly_an R z).meromorphicOrderAt_eq,
    poly_order hz, centered_order]
  rw [ENat.map_natCast, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self,
    WithTop.coe_zero]

theorem residual_ne {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : residual R z ≠ 0 :=
  ((meromorphicNFOn_toMeromorphicNFOn (centered / poly R) univ (mem_univ z)).meromorphicOrderAt_eq_zero_iff).mp
    (residual_order hz)

theorem residual_an (R : ℝ) (z : ℂ) : AnalyticAt ℂ (residual R) z := by
  apply (meromorphicNFOn_toMeromorphicNFOn (centered / poly R) univ
    (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rcases le_or_gt ‖z‖ R with h|h
  · exact (residual_order h).ge
  · rw [meromorphicOrderAt_toMeromorphicNFOn (quotient_meromorphic R) (mem_univ z)]
    have ha : AnalyticAt ℂ (centered / poly R) z :=
      (centered_an z).div (poly_an R z) (poly_ne_outside h)
    exact ha.meromorphicOrderAt_nonneg

theorem residual_diff (R : ℝ) : Differentiable ℂ (residual R) :=
  fun z => (residual_an R z).differentiableAt

theorem residual_fact (R : ℝ) : residual R * poly R = centered := by
  have ha : AnalyticOnNhd ℂ (residual R * poly R) univ :=
    fun z _ => (residual_an R z).mul (poly_an R z)
  have hb : AnalyticOnNhd ℂ centered univ := fun z _ => centered_an z
  apply ha.eq_of_eventuallyEq hb (z₀ := 0)
  filter_upwards [(poly_an R 0).continuousAt.eventually_ne (by simp : poly R 0 ≠ 0)] with z hz
  rw [Pi.mul_apply, residual_eq_div hz, div_mul_cancel₀ _ hz]

theorem residual_deriv_zero (R : ℝ) : deriv (residual R) 0 = 0 := by
  have hn : (fun z : ℂ => residual R (-z)) =ᶠ[𝓝 0] residual R := by
    filter_upwards [(poly_an R 0).continuousAt.eventually_ne (by simp : poly R 0 ≠ 0)] with z hz
    have hp : poly R (-z) = poly R z := by simp only [poly, sectionProd, atom, neg_sq]
    have he : centered (-z) = centered z := by
      simpa only [centered, sub_eq_add_neg] using xi_center_even z
    change residual R (-z) = residual R z
    have hneg : poly R (-z) ≠ 0 := by rw [hp]; exact hz
    rw [residual_eq_div hneg, residual_eq_div hz, hp, he]
  have hn' : HasDerivAt (fun t : ℂ => -t) (-1) 0 := (hasDerivAt_id' (0 : ℂ)).neg
  have hd := (residual_diff R (-0)).hasDerivAt.comp 0 hn'
  have he : HasDerivAt (residual R) (deriv (residual R) 0 * (-1)) 0 := by
    simpa only [neg_zero] using hd.congr_of_eventuallyEq hn.symm
  have h := he.unique (residual_diff R 0).hasDerivAt
  linear_combination -(1/2 : ℂ) * h

end RiemannWetzel.XiZeros
end
