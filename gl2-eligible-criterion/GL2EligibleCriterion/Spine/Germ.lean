import GL2FixedGap.main

/-!
BX09. Pass from local factorizations of a scalar L-function to the
one-sided logarithmic derivative germs used by the boundary argument.
All comparisons with the L-function are made on the open right side.
-/
set_option autoImplicit false
noncomputable section

namespace GL2RankinSelbergProducts.Forward

open Filter GL2Improvement.Boundary
open scoped Topology

def negLog (L : ℂ → ℂ) (z : ℂ) : ℂ := -(deriv L z) / L z

theorem negLog_eq (L : ℂ → ℂ) (z : ℂ) : negLog L z = -logDeriv L z := by
  simp only [negLog, logDeriv_apply, neg_div]

/-- After removal of a pole of order at most m, the continued function
is a power of order k times an analytic unit. -/
def LocalShape (L : ℂ → ℂ) (t : ℝ) (m k : ℕ) : Prop :=
  ∃ V : ℂ → ℂ, AnalyticAt ℂ V (edge t) ∧ V (edge t) ≠ 0 ∧
    ∀ᶠ z in 𝓝 (edge t), 1 < z.re →
      L z * (z - edge t) ^ m = (z - edge t) ^ k * V z

variable {L V : ℂ → ℂ} {t : ℝ} {m k : ℕ}

/-- Exact pole removal, including the case of a regular nonzero value. -/
theorem shape_of_unit (hV : AnalyticAt ℂ V (edge t)) (h0 : V (edge t) ≠ 0)
    (he : ∀ᶠ z in 𝓝 (edge t), 1 < z.re → L z * (z - edge t) ^ m = V z) :
    LocalShape L t m 0 := by
  refine ⟨V, hV, h0, ?_⟩
  simpa only [pow_zero, one_mul] using he

/-- At a regular point the order is obtained from the analytic function. -/
theorem shape_of_analytic (hL : AnalyticAt ℂ L (edge t))
    (hne : ¬ ∀ᶠ z in 𝓝 (edge t), L z = 0) : ∃ n : ℕ, LocalShape L t 0 n := by
  obtain ⟨n, U, hU, h0, he⟩ := hL.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  refine ⟨n, U, hU, h0, ?_⟩
  filter_upwards [he] with z hz
  intro _
  simpa only [pow_zero, mul_one, smul_eq_mul] using hz

/-- A right-sided nonvanishing theorem suffices to rule out the identically
zero germ of a holomorphic continuation. No value on the line is prescribed. -/
theorem shape_of_extension (hV : AnalyticAt ℂ V (edge t))
    (he : ∀ᶠ z in 𝓝 (edge t), 1 < z.re → L z = V z)
    (hne : ∀ z : ℂ, 1 < z.re → L z ≠ 0) : ∃ n : ℕ, LocalShape L t 0 n := by
  have hnonzero : ¬ ∀ᶠ z in 𝓝 (edge t), V z = 0 := by
    intro hzero
    have hray : Tendsto (fun u : ℝ => edge t + (u : ℂ)) (𝓝[>] 0) (𝓝 (edge t)) := by
      have hc : ContinuousAt (fun u : ℝ => edge t + (u : ℂ)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    have hposRay : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
    obtain ⟨u, hu, hpos⟩ := ((hray.eventually (he.and hzero)).and hposRay).exists
    have hright : 1 < (edge t + (u : ℂ)).re := by simpa [edge] using hpos
    exact hne _ hright ((hu.1 hright).trans hu.2)
  obtain ⟨n, U, hU, h0, hf⟩ := shape_of_analytic hV hnonzero
  refine ⟨n, U, hU, h0, ?_⟩
  filter_upwards [he, hf] with z hz hz'
  intro hr
  rw [hz hr]
  exact hz' hr

private theorem right_sub_ne (t : ℝ) {z : ℂ} (hz : 1 < z.re) : z - edge t ≠ 0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  simp [edge] at hz

/-- Differentiate the local identity on a full neighborhood of each
right-hand point. The analytic remainder is the negative logarithmic
derivative of the unit and the signed residue is m minus k. -/
theorem pole_of_shape (h : LocalShape L t m k) :
    PoleAt (negLog L) t ((m : ℝ) - (k : ℝ)) := by
  obtain ⟨U, hU, h0, he⟩ := h
  refine ⟨negLog U, hU.deriv.neg.div hU h0, ?_⟩
  filter_upwards [he.eventually_nhds, hU.eventually_analyticAt,
    hU.continuousAt.eventually_ne h0] with z hz hUz hne
  intro hr
  let d : ℂ → ℂ := fun w => w - edge t
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hright : ∀ᶠ w in 𝓝 z, 1 < w.re := hopen.mem_nhds hr
  have hlocal : L =ᶠ[𝓝 z] fun w => d w ^ k * U w / d w ^ m := by
    filter_upwards [hz, hright] with w hw hrw
    exact (eq_div_iff (pow_ne_zero m (right_sub_ne t hrw))).mpr (hw hrw)
  have hd : HasDerivAt d 1 z := (hasDerivAt_id' z).sub_const (edge t)
  have hdz : d z ≠ 0 := right_sub_ne t hr
  have hk : DifferentiableAt ℂ (fun w => d w ^ k) z := hd.differentiableAt.pow k
  have hm : DifferentiableAt ℂ (fun w => d w ^ m) z := hd.differentiableAt.pow m
  rw [negLog_eq, negLog_eq, (logDeriv_congr_nhds hlocal).eq_of_nhds,
    logDeriv_div (f := fun w => d w ^ k * U w) (g := fun w => d w ^ m) z
      (mul_ne_zero (pow_ne_zero k hdz) hne) (pow_ne_zero m hdz)
      (hk.mul hUz.differentiableAt) hm,
    logDeriv_mul (f := fun w => d w ^ k) (g := U) z
      (pow_ne_zero k hdz) hne hk hUz.differentiableAt,
    logDeriv_fun_pow hd.differentiableAt k, logDeriv_fun_pow hd.differentiableAt m,
    logDeriv_apply d z, hd.deriv]
  simp only [d, Complex.ofReal_sub, Complex.ofReal_natCast, div_eq_mul_inv]
  ring

end GL2RankinSelbergProducts.Forward
end
