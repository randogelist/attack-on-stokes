import CXFourthConverse.Contour.Spine.Basic

/-!
The integrated Perron kernel has two elementary poles, at zero and at
minus one. At all other points the logarithmic derivative contributes
its signed order. In each case the coefficient of the double pole is zero.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open Filter Topology GlobalTheory.ExplicitRect

private def SimpleExpansion (n : ℕ) (p : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,
    integrand n s = residue n p / (s-p) + g s

private theorem analytic_npow (n : ℕ) (hn : 1 ≤ n) (p : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => (n : ℂ)^(s+1)) p := by
  have ha : AnalyticAt ℂ (fun s : ℂ => s+1) p := analyticAt_id.add analyticAt_const
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem : (n : ℂ) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_natCast] using Complex.ofReal_mem_slitPlane.mpr hpos
  exact analyticAt_const.cpow ha hmem

private theorem analytic_zD_at {p : ℂ} (h1 : p ≠ 1) (hz : riemannZeta p ≠ 0) :
    AnalyticAt ℂ zD p := by
  have ha : AnalyticAt ℂ riemannZeta p := by
    rw [← principal_eq]
    exact analyticOff RHRed.Box.principal p h1
  exact ha.deriv.div ha hz

private theorem kernel_expansion {n : ℕ} {p : ℂ} (F : ℂ → ℂ)
    (hF : AnalyticAt ℂ F p) (hr : F p = residue n p)
    (he : ∀ s, integrand n s = F s / (s-p)) : SimpleExpansion n p := by
  refine ⟨dslope F p, analyticAt_dslope hF, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s h
  have hsp : s-p ≠ 0 := sub_ne_zero.mpr h
  rw [he s, eq_add_dslope F p s, hr]
  field_simp [hsp] <;> ring

private theorem expansion_zero (n : ℕ) (hn : 1 ≤ n) : SimpleExpansion n 0 := by
  have hz : AnalyticAt ℂ zD 0 :=
    analytic_zD_at zero_ne_one (by norm_num [riemannZeta_zero])
  have ha : AnalyticAt ℂ (fun s : ℂ => s+1) 0 := analyticAt_id.add analyticAt_const
  refine kernel_expansion (fun s => -zD s * (n : ℂ)^(s+1) / (s+1))
    ((hz.neg.mul (analytic_npow n hn 0)).div ha (by norm_num)) ?_ ?_
  · simp [residue, Complex.cpow_one]
  · intro s
    simp only [integrand, sub_zero, div_eq_mul_inv]
    ring

private theorem zeta_neg_one_ne : riemannZeta (-1) ≠ 0 := by
  have he := riemannZeta_neg_nat_eq_bernoulli 1
  rw [Nat.cast_one, show (1 : ℕ) + 1 = 2 by rfl, bernoulli_two] at he
  rw [he]
  norm_num

private theorem expansion_neg_one (n : ℕ) (hn : 1 ≤ n) :
    SimpleExpansion n (-1) := by
  have hz : AnalyticAt ℂ zD (-1) := analytic_zD_at (by norm_num) zeta_neg_one_ne
  refine kernel_expansion (fun s => -zD s * (n : ℂ)^(s+1) / s)
    ((hz.neg.mul (analytic_npow n hn (-1))).div analyticAt_id (by norm_num)) ?_ ?_
  · norm_num [residue, Complex.cpow_zero] <;> ring
  · intro s
    simp only [integrand, sub_neg_eq_add]

private theorem weighted_expansion {n : ℕ} (hn : 1 ≤ n) {p m : ℂ}
    (h0 : p ≠ 0) (hm : p ≠ -1) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g p)
    (hd : ∀ᶠ s in 𝓝[≠] p, zD s = m / (s-p) + g s)
    (hr : residue n p = -(m * (((n : ℂ)^(p+1) / p) / (p+1)))) :
    SimpleExpansion n p := by
  let W : ℂ → ℂ := fun s => (n : ℂ)^(s+1) / s / (s+1)
  have ha : AnalyticAt ℂ (fun s : ℂ => s+1) p := analyticAt_id.add analyticAt_const
  have hp : p+1 ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr hm
  have hW : AnalyticAt ℂ W p :=
    ((analytic_npow n hn p).div analyticAt_id h0).div ha hp
  have hc : residue n p = -(m * W p) := hr
  refine ⟨fun s => -(m * dslope W p s) - g s * W s,
    ((analyticAt_const.mul (analyticAt_dslope hW)).neg).sub (hg.mul hW), ?_⟩
  filter_upwards [hd, self_mem_nhdsWithin] with s hs h
  have hsp : s-p ≠ 0 := sub_ne_zero.mpr h
  calc
    integrand n s = -(m / (s-p) + g s) * W s := by
      rw [integrand, hs]
      simp only [W, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hc, eq_add_dslope W p s]
      field_simp [hsp] <;> ring

/-- The order term also covers regular points, where it is zero. -/
private theorem simple_expansion (n : ℕ) (hn : 1 ≤ n) (p : ℂ) :
    SimpleExpansion n p := by
  by_cases h0 : p = 0
  · subst p
    exact expansion_zero n hn
  by_cases hm : p = -1
  · subst p
    exact expansion_neg_one n hn
  by_cases h1 : p = 1
  · subst p
    obtain ⟨g, hg, hd⟩ := logDeriv_one RHRed.Box.primitive_one
    have hu : ∀ᶠ s in 𝓝[≠] (1 : ℂ), zD s = (-1 : ℂ) / (s-1) + g s := by
      simpa only [principal_eq, if_pos (rfl : (1 : ℕ) = 1), zD] using hd
    refine weighted_expansion hn h0 hm hg hu ?_
    rw [residue, if_pos rfl, show (1 : ℂ)+1 = 2 by norm_num, Complex.cpow_two]
    ring
  · obtain ⟨g, hg, hd⟩ := logDeriv_pole
      (analyticOff RHRed.Box.principal p h1) (order_ne_top RHRed.Box.principal h1)
    have hu : ∀ᶠ s in 𝓝[≠] p, zD s = (RHRed.Box.mult p : ℂ) / (s-p) + g s := by
      simpa only [zD, RHRed.Box.mult, principal_eq, Complex.ofReal_natCast] using hd
    refine weighted_expansion hn h0 hm hg hu ?_
    simp only [residue, if_neg h1, if_neg h0, if_neg hm, zeroTerm]

/-- Local data for the rectangular residue theorem, with the same
multiplicity convention as the conductor-one box. -/
theorem local_expansion (n k : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 2 ≤ T)
    (p : ℂ) (hp : p ∈ poles k T hT) :
    ∃ (a : ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,
      integrand n s = a / (s-p)^2 + residue n p / (s-p) + g s := by
  clear hp
  obtain ⟨g, hg, he⟩ := simple_expansion n hn p
  refine ⟨0, g, hg, ?_⟩
  simpa only [zero_div, zero_add] using he

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

end
