import StrongMeasuremanCutoffStability
import StrongMeasuremanTorus

/-! # A single resolved cutoff observation implies regularity

The resolution is uniform over all smooth data satisfying the three initial
caps. The measured action comes from the actual coarse Galerkin solution on
the fixed observation slab. -/

namespace StrongMeasureman

open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB AttackOnStokes.XRegular
open scoped ENNReal

noncomputable section
set_option autoImplicit false

private theorem eventually_le_cutoffEigenvalue (C : ℝ) :
    ∃ R : ℕ, ∀ n ≥ R, C ≤ cutoffEigenvalue n := by
  obtain ⟨R, hR⟩ := exists_nat_ge C
  refine ⟨R, fun n hn => ?_⟩
  have hRn : (R : ℝ) ≤ n := by exact_mod_cast hn
  have hcoef : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hrad : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  exact ((hR.trans hRn).trans hrad).trans (le_mul_of_one_le_left (sq_nonneg _) hcoef)

/-- A finite eventual action bound precludes both endpoint and post-lifetime
escape on the observation slab. -/
theorem before_lifetime_of_eventual_action_bound (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    {u : Velocity} {p : Pressure} {τ : ℝ≥0∞} (front : MaximalClassicalFront ν a.val u p τ)
    {T : ℝ} (hT : 0 ≤ T) {K : ℝ≥0∞} (hK : K < ⊤)
    (hb : ∀ᶠ l : ℕ in atTop, action (torusDensity ν hν a) T l ≤ K) :
    ENNReal.ofReal T < τ := by
  by_contra! h
  have he := T3_ACTION_EVENTUALLY_EXCEEDS ν hν a u p τ front T hT h K hK
  obtain ⟨l, hlo, hhi⟩ := (he.and hb).exists
  exact (not_lt_of_ge hhi) hlo

/-- At every sufficiently fine cutoff, one passing observation ensures that
the ordinary maximal lifetime strictly exceeds the entire observation slab.
The resolution depends only on viscosity, slab length, observation bound, and
the common initial cap, independently of the datum and the chosen cutoff. -/
theorem lifetime_gt_of_resolved_observation (ν : ℝ) (hν : 0 < ν) {T M F : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hF : 0 ≤ F) :
    ∃ R : ℕ, ∀ n ≥ R, ∀ a : SmoothDatum,
      ‖smoothDatumSobolev 2 a.val a.property.smooth a.property.periodic‖ ^ 2 ≤ F →
      highOrderEnergy 3 (n+1) ((canonicalFamily ν hν a n).coeff 0) ≤ F →
      canonicalD ν hν a n 0 ≤ F →
      action (torusDensity ν hν a) T n ≤ ENNReal.ofReal M →
      ∀ {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}, MaximalClassicalFront ν a.val u p τ →
        ENNReal.ofReal T < τ := by
  obtain ⟨B, C₂, K₂, C₃, K₃, Cₑ, _, _, _, _, _, _, compare⟩ := observed_action_all_finer
  let V (C K : ℝ) := F * Real.exp (2*ν*T + K/ν*(4*F*Real.exp (C*M)/ν))
  let P := 6 * Real.sqrt latticeSobolevConstant * Real.sqrt (V C₃ K₃)
  let A := Cₑ/ν^3 + 24*P^2/ν
  let U := 1 + F + (2/ν)*B*(V C₂ K₂)^2
  obtain ⟨R, hR⟩ := eventually_le_cutoffEigenvalue (2 * U * Real.exp ((A+1)*T))
  refine ⟨R, ?_⟩
  intro n hn a h₂ h₃ h₁ hp u p τ front
  have hsmall : 2 * (U / cutoffEigenvalue n) * Real.exp ((A+1)*T) ≤ 1 := by
    rw [show 2 * (U / cutoffEigenvalue n) * Real.exp ((A+1)*T) =
        (2 * U * Real.exp ((A+1)*T)) / cutoffEigenvalue n by ring]
    exact (div_le_one (by unfold cutoffEigenvalue; positivity)).mpr (hR n hn)
  have fine := compare ν hν a n hT hM hF h₂ h₃ h₁ hp hsmall
  apply before_lifetime_of_eventual_action_bound ν hν a front hT
    (K := ENNReal.ofReal (8*T/ν^3 + 8*M)) ENNReal.ofReal_lt_top
  filter_upwards [eventually_ge_atTop n] with l hl
  exact (fine l hl).2 T le_rfl

/-- A passing resolved observation on a slab containing the original datum's
QFB time implies ordinary global regularity. -/
theorem regular_of_resolved_observation (ν : ℝ) (hν : 0 < ν) {T M F : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hF : 0 ≤ F) :
    ∃ R : ℕ, ∀ n ≥ R, ∀ a : SmoothDatum,
      ‖smoothDatumSobolev 2 a.val a.property.smooth a.property.periodic‖ ^ 2 ≤ F →
      highOrderEnergy 3 (n+1) ((canonicalFamily ν hν a n).coeff 0) ≤ F →
      canonicalD ν hν a n 0 ≤ F →
      action (torusDensity ν hν a) T n ≤ ENNReal.ofReal M →
      torusQFBWindow ν a ≤ T → Regular3 ν a.val := by
  obtain ⟨R, hR⟩ := lifetime_gt_of_resolved_observation ν hν hT hM hF
  refine ⟨R, ?_⟩
  intro n hn a h₂ h₃ h₁ hp hQ
  obtain ⟨τ, u, p, front⟩ := smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  have hbefore := (ENNReal.ofReal_le_ofReal hQ).trans_lt (hR n hn a h₂ h₃ h₁ hp front)
  exact (regular3_iff_lifetime_top ν hν a.val u p τ front).mpr
    ((T3_NATIVE_ACTION_DICHOTOMY ν hν a u p τ front).2.2.2.2 hbefore)

end
end StrongMeasureman
