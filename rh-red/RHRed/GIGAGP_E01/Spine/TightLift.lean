import RHRed.GIGAGP_E01.Spine.Shared

/-!
GIGA_GP E01 · TightLift
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The height estimates do not require a selected short family.
-/

set_option autoImplicit true

-- New/Endgame/LongForms.lean L19–32, prior to the final coarse estimate.
section
open Finset LinearMap Real Submodule LevelPlaces.LevelForm
variable {P} {D : Data P}

/-- Keep the exact square cost. The single-lift theorem remains unchanged. -/
lemma Data.gp_tight_volume_sq {θ} (o : D.IsFitFamily θ) : HeightLe (2 * D.rowDim *
  (D.logB * D.budget - D.mainHeight + (D.m : ℝ)^2 * D.t * D.x^999))
    fun ι ↦ D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 := by
  -- `vol : 𝔷 ϑ = ‖c ϑ‖ ^ D ∏ⱼ λⱼ ϑ`
  choose c const _ vol using D.volume_iota_eq_prod_liftVolume
  -- each of the `m` lifts has height `D k (log b B₀ - 𝖴)`; `m k B₀ = budget` and `m k 𝖴 = h_main`
  have lifts : HeightLe (D.rowDim * (D.logB * D.budget - D.mainHeight))
      (∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) := (HeightLe.prod
    fun j h ↦ by exact heightLe_liftVolume_ratio o ⟨j, mem_Icc.1 h⟩).mono
    (by simp [mainHeight]; field_simp [(HasLogBound.pos D).ne']; rfl) fun _ ↦ le_rfl
  exact ((lifts.pow 2).mul ((const θ o).pow D.rowDim)).mono
    (by apply le_of_eq; push_cast; ring) fun ι ↦
    (congrArg (‖ι.2 ·‖) (by simp [vol, mul_pow, div_pow, ← pow_mul]; ring)).le
end

section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P} (D : Data P)

lemma Data.gp_short_cost_le : D.x ^ 99 + 5 * D.budget ≤ D.logB * D.budget :=
  D.le_of_hasLogBound
end

set_option autoImplicit false

namespace GPArithmetic
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section
variable {Q : Parameters} (D : Data Q)

/-- The factor 2 is the one in primeSum_eq_sum_localAsk. -/
lemma gp_forced_arch (σ : ℂ ≃+* ℂ) :
    exp ((D.rowDim : ℝ) * D.m * D.k * (D.gpJet - D.dirCost)) ≤ ‖σ (gpPplus D)‖ := by
  have he : D.gpJet - D.dirCost = ∑ p ∈ gpPrimes D, 2 * D.forcedPart p * log p := by
    unfold Data.gpJet Data.dirCost
    rw [sum_sub_distrib, sub_sub_cancel]
    have hσ (τ : D.Φ) := D.primeSum_eq_sum_localAsk (U := ⌈D.x₁⌉₊) le_rfl τ
      (D.le_of_hasLogBound : D.nominalWeight τ ≤ D.a)
    simp_rw [hσ]
    rw [sum_comm]
    simp only [gpPrimes, Data.forcedPart, mul_sum, sum_mul]
  rw [he, mul_sum, exp_sum, gpPplus, map_prod, norm_prod]
  refine prod_le_prod (fun _ _ => (exp_pos _).le) fun p hp => ?_
  have hpos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast, ← exp_log (pow_pos hpos (gpExponent D p)),
    Real.log_pow, exp_le_exp]
  have hc : 2 * (D.rowDim : ℝ) * D.m * D.k * D.forcedPart p ≤ (gpExponent D p : ℝ) :=
    Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (log_natCast_nonneg p))
  exact le_of_eq (by ac_rfl)

/-- Since r + 1 = k + m, the surplus over five budgets is 2m(m−1)B₀. -/
lemma gp_reserve {l : ℕ} (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ l) :
    l * (D.x ^ 99 + 5 * D.budget) +
      D.rowDim * (D.logB * D.budget + (D.m : ℝ)^2 * D.t * D.x^999) ≤
    l * (D.logB * D.budget) +
      D.rowDim * (D.m * (2 * (D.r : ℝ) + 3 * D.k) * D.B₀) := by
  have hmk : D.budget = (D.m : ℝ) * D.k * D.B₀ := by
    unfold Data.B₀
    have hp : 0 < (D.m : ℝ) * D.k := Data.HasLogBound.pos D
    simpa only [Nat.cast_mul] using (mul_div_cancel₀ D.budget hp.ne').symm
  have hr : (D.r : ℝ) = D.k + (D.m : ℝ) - 1 :=
    eq_sub_of_add_eq (by exact_mod_cast D.r_add)
  have hs : D.x^99 + (D.m : ℝ)^2 * D.t * D.x^999 +
      4 / D.b^2 * (D.logB * D.budget - (D.x^99 + 5 * D.budget)) + 2 * (D.m : ℝ) * D.B₀ ≤
      2 * (D.m : ℝ)^2 * D.B₀ := D.le_of_hasLogBound
  have hl := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr D.gp_short_cost_le)
  rw [hmk] at hl hs ⊢
  rw [hr]
  apply sub_nonneg.mp
  convert add_nonneg (sub_nonneg.mpr hl)
    (mul_nonneg (Nat.cast_nonneg D.rowDim) (sub_nonneg.mpr hs)) using 1 <;> ring

end
end GPArithmetic
