import AttackOnTPC.RHTPC.Spine.OddEuler
import AttackOnTPC.RHTPC.Spine.ZetaEuler
import AttackOnTPC.RHTPC.Spine.DyadicSlope
import AttackOnTPC.RHTPC.Spine.AbelBoundary

/-!
# An unconditional source for the Abel coefficient

The Euler factor at 2 contributes a factor approaching 1/2. Comparing
the remaining factors to the inverse zeta product forces slopes above
37/32 along arbitrarily small positive shifts. Only the simple pole of
zeta at one is used here.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

private def twoFactor (s : ℝ) : ℝ := 1 - (2 : ℝ)^(-(1+s))

private theorem twoFactor_limit :
    Tendsto twoFactor (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  have hc : Continuous twoFactor := by
    unfold twoFactor
    fun_prop (disch := norm_num)
  have he : twoFactor 0 = 1/2 := by
    unfold twoFactor
    rw [add_zero, Real.rpow_neg_one]
    norm_num
  rw [← he]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem Euler_slope_limit {F Z : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → Tendsto (fun K => oddProd K s) atTop (𝓝 (F s)))
    (hZ : ∀ s : ℝ, 0 < s → Tendsto (fun K => zetaInvProd K s) atTop (𝓝 (Z s)))
    (hz : Tendsto (fun s => Z s / s) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), (149/128:ℝ) * s ≤ F s := by
  have compare (s : ℝ) (hs : 0 < s) :
      75/128 * Z s ≤ twoFactor s * F s ∧ twoFactor s * F s ≤ Z s := by
    have hu := (hF s hs).const_mul (twoFactor s)
    constructor
    · refine le_of_tendsto_of_tendsto ((hZ s hs).const_mul (75/128)) hu ?_
      filter_upwards [eventually_ge_atTop (6:ℕ)] with K hk
      exact (oddProd_bounds hk hs).1
    · refine le_of_tendsto_of_tendsto hu (hZ s hs) ?_
      filter_upwards [eventually_ge_atTop (6:ℕ)] with K hk
      exact (oddProd_bounds hk hs).2
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have ht := twoFactor_limit
  have hpos := (tendsto_order.1 ht).1 0 (by norm_num)
  have hZ0 : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hmul := hz.mul hi
    rw [mul_zero] at hmul
    exact hmul.congr' (hp.mono fun s hs => div_mul_cancel₀ _ hs.ne')
  constructor
  · have hlow : Tendsto (fun s => 75/128 * Z s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hZ0.const_mul (75/128)
    have hmid : Tendsto (fun s => twoFactor s * F s) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hZ0
        (hp.mono fun s hs => (compare s hs).1) (hp.mono fun s hs => (compare s hs).2)
    have hdiv := hmid.div ht (by norm_num : (1:ℝ)/2 ≠ 0)
    rw [zero_div] at hdiv
    exact hdiv.congr' (hpos.mono fun s hs => mul_div_cancel_left₀ _ hs.ne')
  · have hgap := ((hz.const_mul (75/128)).sub (ht.const_mul (149/128)))
    have he := (tendsto_order.1 hgap).1 0 (by norm_num)
    filter_upwards [hp, hpos, he] with s hs h2 hx
    change 0 < 75/128 * (Z s / s) - 149/128 * twoFactor s at hx
    rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hs] at hx
    refine le_of_mul_le_mul_left ?_ h2
    linarith only [hx, (compare s hs).1]

theorem frequentSlope : FrequentSlope := by
  obtain ⟨F, hF⟩ := oddProd_limit
  obtain ⟨Z, hZ, hz⟩ := zetaInvProd_limit
  obtain ⟨h0, hb⟩ := Euler_slope_limit (F := F) (fun s hs => (hF s hs).2) hZ hz
  have hf := dyadic_slope F h0 hb
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  refine (hf.and_eventually hp).mono ?_
  rintro s ⟨hg, hs⟩
  have hlim := ((hF (2*s) (by positivity)).1.sub (hF s hs).1).div_const s
  exact (tendsto_order.1 hlim).1 (37/32) hg

/-- Only the progression estimate is left in the original Abel window argument. -/
theorem abelWindows_of_cubeBV (hb : CubeBV) : AbelWindows :=
  abelWindows_of_slope frequentSlope (normalizedRow_tendsto hb)

end AttackOnTPC.RHTPC
