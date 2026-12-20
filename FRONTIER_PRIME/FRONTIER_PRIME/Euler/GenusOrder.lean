import FRONTIER_PRIME.Euler.GenusConvergence
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The analytic order of the genus-one product counts occurrences. At a
given point the coincident factors form a finite power. The remaining
product is holomorphic and nonzero there. -/

namespace FrontierPrime.Expanded
open Filter
set_option autoImplicit false

variable {ι : Type*}

private theorem genus_entire (ρ : ι → ℂ) (hs : Summable (fun i => (‖ρ i‖⁻¹)^2)) :
    Differentiable ℂ (fun z => ∏' i, genusFactor (ρ i) z) := by
  rw [← differentiableOn_univ]
  refine (genus_convergence ρ hs).differentiableOn (Eventually.of_forall ?_) isOpen_univ
  intro S
  refine DifferentiableOn.fun_finsetProd (u := S) (f := fun i => genusFactor (ρ i)) ?_
  intro i _
  unfold genusFactor
  simp only [div_eq_mul_inv]
  fun_prop

private theorem genus_deviations (ρ : ι → ℂ) (hs : Summable (fun i => (‖ρ i‖⁻¹)^2))
    (z : ℂ) : Summable (fun i => ‖genusFactor (ρ i) z - 1‖) := by
  have hb : Summable (fun i => ‖z / ρ i‖ ^ 2) := by
    simp only [norm_div]
    simp only [div_eq_mul_inv, mul_pow]
    exact hs.mul_left (‖z‖ ^ 2)
  refine (hb.mul_left 3).of_norm_bounded_eventually ?_
  filter_upwards [hb.tendsto_cofinite_zero.eventually_le_const zero_lt_one] with i hi
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  let w := z / ρ i
  have hw : ‖w‖ ≤ 1 := by
    change ‖w‖ ^ 2 ≤ 1 at hi
    nlinarith only [hi]
  change ‖(1 - w) * Complex.exp w - 1‖ ≤ 3 * ‖w‖ ^ 2
  rw [show (1 - w) * Complex.exp w - 1 =
    (Complex.exp w - 1 - w) - w * (Complex.exp w - 1) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h := mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hw) (norm_nonneg w)
  linarith only [h, Complex.norm_exp_sub_one_sub_id_le hw]

private theorem genus_no_zero (ρ : ι → ℂ) (hs : Summable (fun i => (‖ρ i‖⁻¹)^2))
    (hn : ∀ i, ρ i ≠ 0) (z : ℂ) (hz : ∀ i, ρ i ≠ z) :
    (∏' i, genusFactor (ρ i) z) ≠ 0 := by
  have h (i : ι) : 1 + (genusFactor (ρ i) z - 1) ≠ 0 := by
    rw [add_sub_cancel, genusFactor]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
    intro he
    have he' := (div_eq_iff (hn i)).mp he.symm
    rw [one_mul] at he'
    exact hz i he'.symm
  simpa only [add_sub_cancel] using
    tprod_one_add_ne_zero_of_summable (f := fun i => genusFactor (ρ i) z - 1)
      h (genus_deviations ρ hs z)

private theorem genus_simple {z : ℂ} (hz : z ≠ 0) :
    analyticOrderAt (genusFactor z) z = 1 := by
  let f : ℂ → ℂ := fun w => 1 - w / z
  let g : ℂ → ℂ := fun w => Complex.exp (w / z)
  have hf : AnalyticAt ℂ f z := by unfold f; fun_prop
  have hg : AnalyticAt ℂ g z := by unfold g; fun_prop
  have hd : HasDerivAt f (-(1 / z)) z := ((hasDerivAt_id' z).div_const z).const_sub 1
  have hne : deriv f z ≠ 0 := by
    rw [hd.deriv]
    exact neg_ne_zero.mpr (one_div_ne_zero hz)
  change analyticOrderAt (f * g) z = 1
  rw [analyticOrderAt_mul hf hg, hg.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _),
    add_zero]
  exact hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [f, hz]) hne

theorem genus_order (ρ : ι → ℂ) (hs : Summable (fun i => (‖ρ i‖⁻¹)^2))
    (hn : ∀ i, ρ i ≠ 0) :
    Differentiable ℂ (fun z => ∏' i, genusFactor (ρ i) z) ∧
      ∀ z, analyticOrderAt (fun w => ∏' i, genusFactor (ρ i) w) z =
        (Nat.card {i // ρ i = z} : ℕ∞) := by
  classical
  have hd := genus_entire ρ hs
  refine ⟨hd, ?_⟩
  intro z
  let S : Set ι := {i | ρ i = z}
  change analyticOrderAt (fun w => ∏' i, genusFactor (ρ i) w) z = (Nat.card S : ℕ∞)
  by_cases he : S.Nonempty
  · obtain ⟨a, ha⟩ := he
    change ρ a = z at ha
    have hz : z ≠ 0 := ha ▸ hn a
    have hp : 0 < (‖z‖⁻¹) ^ 2 := by positivity
    have hf : Set.Finite {i | ¬ (‖ρ i‖⁻¹) ^ 2 < (‖z‖⁻¹) ^ 2} :=
      eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually_lt_const hp)
    have hS : S.Finite := by
      apply hf.subset
      intro i hi
      change ρ i = z at hi
      change ¬ (‖ρ i‖⁻¹) ^ 2 < (‖z‖⁻¹) ^ 2
      rw [hi]
      exact lt_irrefl _
    letI : Fintype S := hS.fintype
    let σ : (Sᶜ : Set ι) → ℂ := fun i => ρ i.val
    let T : ℂ → ℂ := fun w => ∏' i, genusFactor (σ i) w
    have hσ : Summable (fun i => (‖σ i‖⁻¹)^2) := hs.subtype (Sᶜ : Set ι)
    have hT : AnalyticAt ℂ T z := (genus_entire σ hσ).analyticAt z
    have hTz : T z ≠ 0 := genus_no_zero σ hσ (fun i => hn i.val) z (fun i => i.property)
    have hsplit : (fun w => ∏' i, genusFactor (ρ i) w) =
        (genusFactor z) ^ Fintype.card S * T := by
      funext w
      have hm : Multipliable (fun i => genusFactor (σ i) w) := by
        simpa only [add_sub_cancel] using
          multipliable_one_add_of_summable (f := fun i => genusFactor (σ i) w - 1)
            (genus_deviations σ hσ w)
      have hk (i : S) : ρ i.val = z := i.property
      rw [← Multipliable.tprod_mul_tprod_compl
        (f := fun i => genusFactor (ρ i) w) (s := S) Multipliable.of_finite hm,
        tprod_fintype]
      change (∏ i : S, genusFactor (ρ i.val) w) * T w = genusFactor z w ^ Fintype.card S * T w
      simp only [hk, Finset.prod_const, Finset.card_univ]
    have hg : AnalyticAt ℂ (genusFactor z) z := by unfold genusFactor; fun_prop
    rw [hsplit, analyticOrderAt_mul (hg.pow (Fintype.card S)) hT, hT.analyticOrderAt_eq_zero.mpr hTz,
      add_zero, analyticOrderAt_pow hg, genus_simple hz, Nat.card_eq_fintype_card]
    simp
  · letI : IsEmpty S := ⟨fun i => he ⟨i.val, i.property⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact (hd.analyticAt z).analyticOrderAt_eq_zero.mpr
      (genus_no_zero ρ hs hn z (fun i hi => he ⟨i, hi⟩))

end FrontierPrime.Expanded
