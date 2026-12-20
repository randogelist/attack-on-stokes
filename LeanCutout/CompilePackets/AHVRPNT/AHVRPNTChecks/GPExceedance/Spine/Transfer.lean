import AHVRPNTChecks.GPExceedance.Spine.Geometry
import AHVRPNTChecks.GPExceedance.Spine.Germ

/-! The nearest isolated zero fixes the eventual strict inequality. Multiplicities need only be positive. -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace AHVR.PrimeReconstruction.GPExceedance

/-- No pole in the closed critical disk. -/
theorem regular_limit {t : ℝ} (ht : t ≠ 0)
    (h : ∀ z ∈ riemannZetaZeros, 3/2 < ‖center t - z‖) :
    Tendsto (fun k : ℕ => (3/2 : ℂ)^(k+1) * discrepancy k t) atTop (𝓝 0) := by
  have hd := coeff_decay (c := center t) (u := (3/2 : ℂ)) (f := regLog) (by
    intro s hs
    rw [norm_scale] at hs
    exact regLog_regular (fun hz => (h s hz).not_ge hs))
  have hl := (finite_to_regLog ht norm_scale.le).add hd
  rw [add_zero] at hl
  refine hl.congr fun k => ?_
  ring

/-- After multiplying by the nearest displacement, the only surviving
Taylor coefficient is minus the positive integral multiplicity. -/
theorem nearest_limit {t : ℝ} (ht : t ≠ 0) {z : ℂ} (hz : z ∈ riemannZetaZeros)
    (hr : ‖center t - z‖ < 3/2)
    (h : ∀ w ∈ riemannZetaZeros, w ≠ z → ‖center t - z‖ < ‖center t - w‖) :
    ∃ m : ℕ, 0 < m ∧ Tendsto
      (fun k : ℕ => (center t-z)^(k+1) * discrepancy k t) atTop (𝓝 (-(m : ℂ))) := by
  have hc : center t ≠ z := by
    intro he
    exact riemannZeta_ne_zero_of_one_le_re
      (show 1 ≤ z.re by rw [← he]; norm_num [center]) (mem_riemannZetaZeros.mp hz)
  obtain ⟨m, g, hm, hg, he⟩ := regLog_at_zero hz
  have ha (s : ℂ) (hs : ‖center t-s‖ ≤ ‖center t-z‖) : AnalyticAt ℂ g s := by
    apply hg
    by_cases hsz : s = z
    · exact Or.inl hsz
    · exact Or.inr fun hw => (h s hw hsz).not_ge hs
  have hgc := ha (center t) (by rw [sub_self, norm_zero]; exact norm_nonneg _)
  have heq : regLog =ᶠ[𝓝 (center t)] fun s => g s - (m : ℂ)/(s-z) := by
    filter_upwards [eventually_ne_nhds hc] with s hs
    exact he s hs
  have hcoef (k : ℕ) : coeff regLog (center t) k =
      coeff g (center t) k - (m : ℂ)/(center t-z)^(k+1) := by
    rw [coeff_congr heq k, coeff_sub hgc (analytic_fraction hc _),
      coeff_fraction _ _ k hc]
  have hd := coeff_decay (c := center t) (u := center t-z) (f := g) ha
  have hl := ((finite_to_regLog ht hr.le).add hd).sub_const (m : ℂ)
  rw [add_zero, zero_sub] at hl
  refine ⟨m, hm, hl.congr fun k => ?_⟩
  rw [hcoef]
  have hn := pow_ne_zero (k+1) (sub_ne_zero.mpr hc)
  field_simp <;> ring

private theorem below_threshold {t : ℝ}
    (h : Tendsto (fun k : ℕ => (3/2 : ℂ)^(k+1) * discrepancy k t) atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop, t ∉ exceed k := by
  have hn := h.norm
  rw [norm_zero] at hn
  filter_upwards [(tendsto_order.1 hn).2 1 zero_lt_one] with k hk
  rw [norm_mul, norm_pow, norm_scale] at hk
  change ¬ (2/3 : ℝ)^(k+1) < ‖discrepancy k t‖
  apply not_lt.mpr
  apply le_of_mul_le_mul_left _ (pow_pos (show (0 : ℝ) < 3/2 by norm_num) (k+1))
  rw [← mul_pow, show (3/2 : ℝ) * (2/3) = 1 by norm_num, one_pow]
  exact hk.le

private theorem above_threshold {t : ℝ} {d : ℂ} (hr : ‖d‖ < 3/2)
    {m : ℕ} (hm : 0 < m)
    (h : Tendsto (fun k : ℕ => d^(k+1) * discrepancy k t) atTop (𝓝 (-(m : ℂ)))) :
    ∀ᶠ k : ℕ in atTop, t ∈ exceed k := by
  have hn := h.norm
  rw [norm_neg, Complex.norm_natCast] at hn
  have hq : ‖d‖ * (2/3 : ℝ) < 1 := by linarith
  have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ ‖d‖ * (2/3 : ℝ)) hq).comp (tendsto_add_atTop_nat 1)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨b,hb,hb'⟩ := exists_between hm'
  filter_upwards [(tendsto_order.1 hsmall).2 b hb, (tendsto_order.1 hn).1 b hb'] with k h₁ h₂
  have hk : (‖d‖ * (2/3 : ℝ))^(k+1) < ‖d^(k+1) * discrepancy k t‖ := h₁.trans h₂
  rw [mul_pow, norm_mul, norm_pow] at hk
  exact lt_of_mul_lt_mul_left hk (pow_nonneg (norm_nonneg _) _)

/-- Boundary intersections, ties between distinct zeros and t = 0 are null. -/
theorem agreement_ae :
    ∀ᵐ t : ℝ ∂volume, ∀ᶠ k : ℕ in atTop, t ∈ exceed k ↔ t ∈ shadow := by
  filter_upwards [regular_ae, nearest_ae, Measure.ae_ne volume (0 : ℝ)] with t h₁ h₂ ht
  by_cases hs : t ∈ shadow
  · obtain ⟨z,hz,hr,hn⟩ := h₂ hs
    obtain ⟨m,hm,hl⟩ := nearest_limit ht hz hr hn
    filter_upwards [above_threshold hr hm hl] with k hk
    exact iff_of_true hk hs
  · filter_upwards [below_threshold (regular_limit ht (h₁ hs))] with k hk
    exact iff_of_false hk hs

end AHVR.PrimeReconstruction.GPExceedance
