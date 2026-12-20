import AttackOnTPC.RHTPC.Spine.AbelGap
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A one-sided dyadic slope near zero

An eventual upper bound on the dyadic slope would keep the positive excess
over a line bounded away from zero under successive halvings.
-/

set_option autoImplicit false
open Filter Topology

namespace AttackOnTPC.RHTPC

theorem dyadic_slope (F : ℝ → ℝ)
    (hz : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), (149/128 : ℝ) * s ≤ F s) :
    ∃ᶠ s in 𝓝[>] (0 : ℝ), (37/32 : ℝ) < (F (2*s) - F s) / s := by
  by_contra hn
  have hup : ∀ᶠ s in 𝓝[>] (0 : ℝ), (F (2*s) - F s) / s ≤ 37/32 :=
    (not_frequently.mp hn).mono fun _ h => le_of_not_gt h
  obtain ⟨x, hx, hsmall⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp (hb.and hup)
  let G (t : ℝ) := F t - (37/32) * t
  have hstart : 0 < G x := by
    have hl := (hsmall (show x ∈ Set.Ioc 0 x from ⟨hx, le_rfl⟩)).1
    unfold G
    linarith only [hx, hl]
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
      rw [hstep j] at hh
      refine ih.trans ?_
      unfold G
      linarith only [hh, hstep j]
  have hu : Tendsto u atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    simpa only [u, mul_zero] using ht.const_mul x
  have hur : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall fun j => hpos j⟩
  have hlim : Tendsto (fun j => G (u j)) atTop (𝓝 0) := by
    simpa only [G, Function.comp_apply, mul_zero, sub_zero] using
      (hz.comp hur).sub (hu.const_mul (37/32 : ℝ))
  exact hstart.not_ge (ge_of_tendsto hlim (Eventually.of_forall hchain))

end AttackOnTPC.RHTPC
