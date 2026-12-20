import AttackOnTPC.RHTPC.Spine.EulerOrder
import AttackOnTPC.RHTPC.Spine.EulerSlope

/-!
# An eventual Euler slope

After removal of the local factor at 2 the correction to the zeta
product is monotone. The lower slope therefore holds on an entire
punctured interval. The distribution estimate can choose the shift.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

private theorem double_zero_right :
    Tendsto (fun s : ℝ => 2 * s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hi : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hi.const_mul 2
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    change 0 < 2 * s
    positivity

private theorem Euler_slope_order {F Z : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → Tendsto (fun K => oddProd K s) atTop (𝓝 (F s)))
    (hZ : ∀ s : ℝ, 0 < s → Tendsto (fun K => zetaInvProd K s) atTop (𝓝 (Z s)))
    (hz : Tendsto (fun s => Z s / s) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (37/32:ℝ) < (F (2*s) - F s) / s := by
  have hb := (Euler_slope_limit hF hZ hz).2
  have ht := twoFactor_limit
  have hl := (ht.mul (hz.comp double_zero_right)).const_mul 2
  have hr := ((ht.comp double_zero_right).mul hz).const_mul (297/149)
  have he := (tendsto_order.1 (hl.sub hr)).1 0 (by norm_num)
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [hp, hb, he, (tendsto_order.1 hz).1 0 zero_lt_one,
    (tendsto_order.1 (ht.comp double_zero_right)).1 0 (by norm_num)]
    with s hs hslope hgap hzpos htpos
  have h2 : 0 < 2 * s := by positivity
  change 0 < Z s / s at hzpos
  change 0 < twoFactor (2*s) at htpos
  have hzs := (lt_div_iff₀ hs).mp hzpos
  rw [zero_mul] at hzs
  have hcross : twoFactor s * F s * Z (2*s) ≤ twoFactor (2*s) * F (2*s) * Z s := by
    refine le_of_tendsto_of_tendsto
      (((hF s hs).const_mul (twoFactor s)).mul (hZ _ h2))
      (((hF _ h2).const_mul (twoFactor (2*s))).mul (hZ _ hs)) ?_
    filter_upwards [eventually_ge_atTop (6:ℕ)] with K hK
    exact oddProd_order hK hs (by linarith)
  change 0 < 2 * (twoFactor s * (Z (2*s) / (2*s))) -
    297/149 * (twoFactor (2*s) * (Z s / s)) at hgap
  have hcomp : 297/149 * (twoFactor (2*s) * Z s) < twoFactor s * Z (2*s) := by
    field_simp at hgap
    linarith only [hgap]
  have hpos : 0 < F s := lt_of_lt_of_le (by positivity) hslope
  have hd : 297/149 * F s < F (2*s) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos htpos hzs).le
    linarith only [mul_lt_mul_of_pos_right hcomp hpos, hcross]
  exact (lt_div_iff₀ hs).2 (by linarith only [hd, hslope])

theorem eventualSlope :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop,
      37/32 < (oddSeries K (2*s) - oddSeries K s) / s := by
  obtain ⟨F, hF⟩ := oddProd_limit
  obtain ⟨Z, hZ, hz⟩ := zetaInvProd_limit
  have he := Euler_slope_order (F := F) (fun s hs => (hF s hs).2) hZ hz
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [he, hp] with s hg hs
  have hlim := ((hF (2*s) (by positivity)).1.sub (hF s hs).1).div_const s
  exact (tendsto_order.1 hlim).1 (37/32) hg

end AttackOnTPC.RHTPC
