import StoppedEndpoint
import AdaptiveBadMass

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section
open Filter
open scoped BigOperators Topology

namespace AdaptiveEndpoint

/-- The sole adopted project limit condition, on the literal adaptive
endpoint certificate and the fixed block length 160*m. -/
def ProjectEndpointNull : Prop :=
  ∃ X k : ℕ → ℕ,
    (∀ j, 2 ≤ X j) ∧ (∀ j, 1 ≤ k j) ∧
    Tendsto X atTop atTop ∧ Tendsto k atTop atTop ∧
    Tendsto (fun j => adaptiveEpsilon (X j) (k j)) atTop (𝓝 0)

/-- The equivalent stopped-certificate formulation of the same adopted
project condition. It is not an additional premise of the closure theorem. -/
def ProjectStoppedNull : Prop :=
  ∃ X k : ℕ → ℕ,
    (∀ j, 2 ≤ X j) ∧ (∀ j, 1 ≤ k j) ∧
    Tendsto X atTop atTop ∧ Tendsto k atTop atTop ∧
    Tendsto (fun j => stoppedEpsilon (X j) (k j)) atTop (𝓝 0)

theorem project_endpoint_null_iff_stopped :
    ProjectEndpointNull ↔ ProjectStoppedNull := by
  constructor
  · rintro ⟨X, k, hX2, hk1, hX, hk, he⟩
    refine ⟨X, k, hX2, hk1, hX, hk, ?_⟩
    have hXp : ∀ j, 0 < X j := by
      intro j
      have := hX2 j
      omega
    exact (endpoint_limits_equivalent hXp hk).mp he
  · rintro ⟨X, k, hX2, hk1, hX, hk, he⟩
    refine ⟨X, k, hX2, hk1, hX, hk, ?_⟩
    have hXp : ∀ j, 0 < X j := by
      intro j
      have := hX2 j
      omega
    exact (endpoint_limits_equivalent hXp hk).mpr he

theorem survivor_mass_tendsto_of_endpoint_limit {X k : ℕ → ℕ}
    (hX2 : ∀ j, 2 ≤ X j) (hX : Tendsto X atTop atTop)
    (hk : Tendsto k atTop atTop)
    (he : Tendsto (fun j => adaptiveEpsilon (X j) (k j)) atTop (𝓝 0)) :
    Tendsto (fun j => survivorMass (X j) (k j)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun j => lt_of_lt_of_le ha (survivorMass_nonneg _ _))
  · intro ε hε
    let δ : ℝ := ε * gap / 4
    have hδ : 0 < δ := by
      exact div_pos (mul_pos hε gap_pos) (by norm_num)
    obtain ⟨X₀, K₀, _, hbound⟩ := adaptive_mass_bound δ hδ
    have hsmall : ∀ᶠ j in atTop, adaptiveEpsilon (X j) (k j) < ε * gap / 2 :=
      (tendsto_order.mp he).2 _ (div_pos (mul_pos hε gap_pos) (by norm_num))
    filter_upwards [hX.eventually (eventually_ge_atTop X₀),
      hk.eventually (eventually_ge_atTop K₀), hsmall] with j hjX hjk hje
    have hp : 0 < X j := by have := hX2 j; omega
    have hb := hbound (X j) (k j) hjX hjk hp
    dsimp [δ] at hb
    have hstrict : gap * survivorMass (X j) (k j) < gap * ε := by nlinarith
    nlinarith [gap_pos]

theorem bad_endpoint_ne_one {u : ℕ} (hb : ConditionalClosure.Bad u)
    (ho : u % 2 = 1) (k : ℕ) : endpoint k u ≠ 1 := by
  rw [endpoint_eq_orbit]
  have hs : ConditionalClosure.Bad (syracuse u) :=
    ⟨syracuse_pos u, fun ht => hb.2 ((terminates_syracuse hb.1 ho).mp ht)⟩
  exact bad_ne_one (bad_sOrbit _ hs (syracuse_odd u))

theorem oddBadMass_le_survivorMass (X k : ℕ) : oddBadMass X ≤ survivorMass X k := by
  classical
  apply div_le_div_of_nonneg_right _ (W_nonneg X)
  unfold oddBadWeight survivorWeight
  apply Finset.sum_le_sum
  intro u hu
  have ho : u % 2 = 1 := (Finset.mem_filter.mp hu).2
  by_cases hb : ConditionalClosure.Bad u
  · simp [hb, survivorIndicator, bad_endpoint_ne_one hb ho k]
  · simp only [hb, ite_false]
    exact mul_nonneg (rawWeight_nonneg u) (survivorIndicator_nonneg k u)

theorem bad_mass_le_twice_survivor {X : ℕ} (hX : 0 < X) (k : ℕ) :
    ConditionalClosure.logMass ConditionalClosure.Bad X ≤ 2 * survivorMass X k :=
  (bad_logMass_le_twice_odd hX).trans
    (mul_le_mul_of_nonneg_left (oddBadMass_le_survivorMass X k) (by norm_num))

theorem bad_mass_tendsto_of_endpoint_limit {X k : ℕ → ℕ}
    (hX2 : ∀ j, 2 ≤ X j) (hX : Tendsto X atTop atTop)
    (hk : Tendsto k atTop atTop)
    (he : Tendsto (fun j => adaptiveEpsilon (X j) (k j)) atTop (𝓝 0)) :
    Tendsto (fun j => ConditionalClosure.logMass ConditionalClosure.Bad (X j))
      atTop (𝓝 0) := by
  have hq := survivor_mass_tendsto_of_endpoint_limit hX2 hX hk he
  have ht : Tendsto (fun j => 2 * survivorMass (X j) (k j)) atTop (𝓝 0) := by
    simpa using hq.const_mul 2
  exact squeeze_zero (fun j => ConditionalClosure.logMass_nonneg _ _)
    (fun j => bad_mass_le_twice_survivor (by have := hX2 j; omega) (k j)) ht

theorem project_endpoint_null_implies_bad_null (project : ProjectEndpointNull) :
    ConditionalClosure.LowerLogZero ConditionalClosure.Bad := by
  obtain ⟨X, k, hX2, _, hX, hk, he⟩ := project
  have hb := bad_mass_tendsto_of_endpoint_limit hX2 hX hk he
  intro ε hε X₀
  have hs := (tendsto_order.mp hb).2 ε hε
  obtain ⟨j, hjX, hjSmall⟩ :=
    ((hX.eventually (eventually_ge_atTop X₀)).and hs).exists
  exact ⟨X j, hjX, hX2 j, hjSmall⟩

theorem project_endpoint_null_implies_finite_class_null (project : ProjectEndpointNull) :
    ConditionalClosure.FiniteClassNull :=
  ConditionalClosure.bad_null_implies_finite_class_null
    (project_endpoint_null_implies_bad_null project)

/-- Mazur remains an explicit external premise. The project input is exactly
the adopted endpoint limit, with no additional arithmetic estimate field. -/
theorem collatz_of_mazur_and_project_endpoint_null
    (mazur : ConditionalClosure.MazurInput) (project : ProjectEndpointNull) :
    CollatzDensity.OrdinaryCollatz :=
  ConditionalClosure.bad_log_null_implies_collatz mazur
    (project_endpoint_null_implies_bad_null project)

theorem project_endpoint_conditional_anchor
    (mazur : ConditionalClosure.MazurInput) (project : ProjectEndpointNull) :
    ConditionalClosure.LowerLogZero ConditionalClosure.Bad ∧
    ConditionalClosure.FiniteClassNull ∧ CollatzDensity.OrdinaryCollatz :=
  ⟨project_endpoint_null_implies_bad_null project,
    project_endpoint_null_implies_finite_class_null project,
    collatz_of_mazur_and_project_endpoint_null mazur project⟩

end AdaptiveEndpoint
