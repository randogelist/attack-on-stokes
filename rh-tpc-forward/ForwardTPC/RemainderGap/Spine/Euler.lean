import ForwardTPC.RemainderGap.Spine.Criterion
import AttackOnTPC.RHTPC.Spine.EulerSlope

/-!
# The sharp lower slope from finite Euler products

The argument refines EulerCompare and DyadicSlope in AttackOnTPC by carrying
the entire finite product through the comparison.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

private theorem gap_local_euler {x s : ℝ} (hx : 3 ≤ x) (hs : 0 < s) :
    0 ≤ (1 - 1 / (x-1)^2) * (1 - x^(-(1+s))) ∧
    (1 - 1 / (x-1)^2) * (1 - x^(-(1+s))) ≤ 1 - x^(-s)/(x-1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hdiff : 0 < x-1 := by linarith
  have hsq : 1 ≤ (x-1)^2 := one_le_pow₀ (by linarith)
  have hz : x^(-(1+s)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hu : x^(-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have he : 1 - x^(-s)/(x-1) =
      (1 - 1 / (x-1)^2) * (1 - x^(-(1+s))) + (1 - x^(-s))/(x-1)^2 := by
    rw [show -(1+s) = -s - 1 by ring, Real.rpow_sub hx0, Real.rpow_one]
    field_simp
    ring
  refine ⟨mul_nonneg (sub_nonneg.mpr (div_le_self zero_le_one hsq)) (sub_nonneg.mpr hz), ?_⟩
  rw [he]
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hu) (sq_nonneg _))

/-- Retaining the full finite twin factor avoids any fixed numerical loss. -/
theorem gap_euler_finite {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 0 < s) :
    twinFactor K / 2 * zetaInvProd K s ≤ twoFactor s * oddProd K s := by
  let P := (Finset.Icc 3 K).filter Nat.Prime
  let T (p : ℕ) := 1 - 1 / ((p : ℝ) - 1)^2
  let Z (p : ℕ) := 1 - (p : ℝ)^(-(1+s))
  let U (p : ℕ) := 1 - (p : ℝ)^(-s) / ((p : ℝ) - 1)
  have hsplit : (Finset.Icc 2 K).filter Nat.Prime = insert 2 P := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hp, hpk⟩, hpr⟩
      rcases eq_or_ne p 2 with he | he
      · exact Or.inl he
      · exact Or.inr ⟨⟨by omega, hpk⟩, hpr⟩
    · rintro (rfl | ⟨⟨hp, hpk⟩, hpr⟩)
      · exact ⟨⟨le_rfl, hK⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpk⟩, hpr⟩
  have htwo : 2 ∉ P := by simp [P]
  have hZ : zetaInvProd K s = twoFactor s * ∏ p ∈ P, Z p := by
    unfold zetaInvProd twoFactor
    rw [hsplit, Finset.prod_insert htwo, Nat.cast_two]
  have hlocal (p : ℕ) (hp : p ∈ P) : 0 ≤ T p * Z p ∧ T p * Z p ≤ U p := by
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact gap_local_euler (by exact_mod_cast h3 : (3 : ℝ) ≤ p) hs
  have hT : twinFactor K / 2 = ∏ p ∈ P, T p := by
    change (2 * ∏ p ∈ P, T p) / 2 = ∏ p ∈ P, T p
    ring
  have h2 : 0 ≤ twoFactor s :=
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : -(1+s) ≤ 0))
  rw [hZ, hT, mul_left_comm, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ h2
  change (∏ p ∈ P, T p * Z p) ≤ ∏ p ∈ P, U p
  exact Finset.prod_le_prod (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)

/-- Every slope strictly below the singular series is a lower bound near zero. -/
theorem gap_euler_lower {F Z : ℝ → ℝ}
    (hF : ∀ s : ℝ, 0 < s → Tendsto (fun K => oddProd K s) atTop (𝓝 (F s)))
    (hZ : ∀ s : ℝ, 0 < s → Tendsto (fun K => zetaInvProd K s) atTop (𝓝 (Z s)))
    (hz : Tendsto (fun s => Z s / s) (𝓝[>] (0:ℝ)) (𝓝 1)) {a : ℝ} (ha : a < twinSeries) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), a * s ≤ F s := by
  have compare (s : ℝ) (hs : 0 < s) :
      twinSeries / 2 * Z s ≤ twoFactor s * F s := by
    refine le_of_tendsto_of_tendsto ((twinSeries_limit.div_const 2).mul (hZ s hs))
      ((hF s hs).const_mul (twoFactor s)) ?_
    filter_upwards [eventually_ge_atTop (2:ℕ)] with K hK
    exact gap_euler_finite hK hs
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hpos := (tendsto_order.1 twoFactor_limit).1 0 (by norm_num)
  have hgap := (hz.const_mul (twinSeries/2)).sub (twoFactor_limit.const_mul a)
  have he := (tendsto_order.1 hgap).1 0 (by linarith only [ha])
  filter_upwards [hp, hpos, he] with s hs h2 hx
  change 0 < twinSeries/2 * (Z s / s) - a * twoFactor s at hx
  rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hs] at hx
  refine le_of_mul_le_mul_left ?_ h2
  linarith only [hx, compare s hs]

/-- If F tends to zero and dominates a line of slope b on the right,
then at arbitrarily small scales the dyadic slope exceeds any a < b. -/
theorem gap_dyadic_slope (F : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hz : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), b * s ≤ F s) :
    ∃ᶠ s in 𝓝[>] (0 : ℝ), a < (F (2*s) - F s) / s := by
  by_contra hn
  have hup : ∀ᶠ s in 𝓝[>] (0 : ℝ), (F (2*s) - F s) / s ≤ a :=
    (not_frequently.mp hn).mono fun _ h => le_of_not_gt h
  obtain ⟨x, hx, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp (hb.and hup)
  let G (t : ℝ) := F t - a * t
  have hstart : 0 < G x := by
    have hl := (hsmall (show x ∈ Set.Ioc 0 x from ⟨hx, le_rfl⟩)).1
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hab hx).trans_le hl)
  let u (j : ℕ) := x * (1/2 : ℝ)^j
  have hpos (j : ℕ) : 0 < u j := by unfold u; positivity
  have hstep (j : ℕ) : 2 * u (j+1) = u j := by
    unfold u
    rw [pow_succ]
    ring
  have hle (j : ℕ) : u j ≤ x := by
    induction j with
    | zero => simp [u]
    | succ j ih => linarith only [ih, hstep j, hpos (j+1)]
  have hchain (j : ℕ) : G x ≤ G (u j) := by
    induction j with
    | zero => simp [u]
    | succ j ih =>
      have hj : u (j+1) ∈ Set.Ioc 0 x := ⟨hpos _, hle _⟩
      have hh := (div_le_iff₀ (hpos (j+1))).mp (hsmall hj).2
      refine ih.trans ?_
      rw [← hstep j]
      unfold G
      linarith only [hh]
  have hu : Tendsto u atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simpa only [u, mul_zero] using ht.const_mul x
  have hur : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall fun j => hpos j⟩
  have hlim : Tendsto (fun j => G (u j)) atTop (𝓝 0) := by
    simpa only [G, Function.comp_apply, mul_zero, sub_zero] using
      (hz.comp hur).sub (hu.const_mul a)
  exact hstart.not_ge (ge_of_tendsto hlim (Eventually.of_forall hchain))

/-- The finite odd-series slopes exceed each strict lower bound for
the singular series at arbitrarily small positive shifts. -/
theorem gap_slope {a : ℝ} (ha : a < twinSeries) :
    ∃ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop,
      a < (oddSeries K (2*s) - oddSeries K s) / s := by
  obtain ⟨b,hab,hb⟩ := exists_between ha
  obtain ⟨F, hF⟩ := oddProd_limit
  obtain ⟨Z, hZ, hz⟩ := zetaInvProd_limit
  have h0 := (Euler_slope_limit (F := F) (fun s hs => (hF s hs).2) hZ hz).1
  have hline := gap_euler_lower (F := F) (fun s hs => (hF s hs).2) hZ hz hb
  have hf := gap_dyadic_slope F hab h0 hline
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  refine (hf.and_eventually hp).mono ?_
  rintro s ⟨hg, hs⟩
  have hlim := ((hF (2*s) (by positivity)).1.sub (hF s hs).1).div_const s
  exact (tendsto_order.1 hlim).1 a hg

end AttackOnTPC.RHTPC
end
