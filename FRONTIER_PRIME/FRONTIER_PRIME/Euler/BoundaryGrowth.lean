import FRONTIER_PRIME.Expanded

/-! A zero on the boundary would outweigh the cubic pole in the
three-point product. Only the limit from the right at 1 is needed. -/

namespace FrontierPrime.Expanded
open Filter
open scoped Topology
set_option autoImplicit false

private theorem boundary_cancel {a : ℝ} (ha : a ≠ 0) (u v w : ℝ) :
    (a * u) ^ 3 * (v / a) ^ 4 * w * a = u ^ 3 * v ^ 4 * w := by
  field_simp <;> ring

theorem boundary_absurd (K : Type) [Field K] [NumberField K]
    (F : TheEndOfRH.DedekindContinuation K) {t : ℝ} (ht : t ≠ 0)
    (hzero : F.value (1 + (t : ℂ) * Complex.I) = 0)
    (hprod : ∀ x : ℝ, 1 < x →
      1 ≤ ‖F.value (x : ℂ)‖ ^ 3 *
        ‖F.value ((x : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
        ‖F.value ((x : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I)‖) : False := by
  let a := (t : ℂ) * Complex.I
  let b := (2 : ℂ) * (t : ℂ) * Complex.I
  change F.value (1 + a) = 0 at hzero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hshift (c : ℂ) (hc : c ≠ 0) : DifferentiableAt ℂ F.value (1 + c) := by
    have hne : 1 + c ≠ 1 := fun h => hc (add_left_cancel (h.trans (add_zero 1).symm))
    exact F.holomorphic.differentiableAt (isOpen_compl_singleton.mem_nhds hne)
  have ha := hshift a (mul_ne_zero ht' Complex.I_ne_zero)
  have hb := hshift b (mul_ne_zero (mul_ne_zero two_ne_zero ht') Complex.I_ne_zero)
  have hgt : ∀ᶠ x in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
  have hne : ∀ᶠ x in 𝓝[>] (1 : ℝ), (x : ℂ) ≠ 1 := by
    filter_upwards [hgt] with x hx
    exact_mod_cast hx.ne'
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hpole : Tendsto (fun x : ℝ => ‖(x : ℂ) - 1‖ * ‖F.value (x : ℂ)‖)
      (𝓝[>] 1) (𝓝 ‖(NumberField.dedekindZeta_residue K : ℂ)‖) := by
    refine (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm.congr' ?_
    filter_upwards [hgt] with x hx
    have he := F.euler_agreement (x : ℂ) (by simpa only [Complex.ofReal_re] using hx)
    simp only [Function.comp_apply, he, Complex.ofReal_sub, Complex.ofReal_one, norm_mul]
  have hpath : Tendsto (fun x : ℝ => (x : ℂ) + a) (𝓝[>] 1) (𝓝[≠] (1 + a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.add tendsto_const_nhds, ?_⟩
    filter_upwards [hne] with x hx
    exact fun h => hx (add_right_cancel h)
  have hquot : Tendsto (fun x : ℝ => ‖F.value ((x : ℂ) + a)‖ / ‖(x : ℂ) - 1‖)
      (𝓝[>] 1) (𝓝 ‖deriv F.value (1 + a)‖) := by
    refine (ha.hasDerivAt.tendsto_slope.comp hpath).norm.congr ?_
    intro x
    simp only [Function.comp_apply, slope_def_field, hzero, sub_zero,
      add_sub_add_right_eq_sub, norm_div]
  have htwice : Tendsto (fun x : ℝ => ‖F.value ((x : ℂ) + b)‖)
      (𝓝[>] 1) (𝓝 ‖F.value (1 + b)‖) :=
    (hb.continuousAt.tendsto.comp (hc.add tendsto_const_nhds)).norm
  have hdist : Tendsto (fun x : ℝ => ‖(x : ℂ) - 1‖) (𝓝[>] 1) (𝓝 0) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[>] 1) (𝓝 1) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hc.sub h1).norm
  have hlim := (((hpole.pow 3).mul (hquot.pow 4)).mul htwice).mul hdist
  rw [mul_zero] at hlim
  have hbad : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hgt, hne] with x hx hx'
    have hnorm : ‖(x : ℂ) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx')
    exact (hprod x hx).trans_eq (boundary_cancel hnorm _ _ _).symm
  exact one_pos.not_ge hbad

end FrontierPrime.Expanded
