import FrontierArchive.Deployment.FrontierAAnalysis

/-
Abstract countermodels and a cofinal-subsequence lifting theorem.

These results do not identify any array below with a Collatz failure
operator.  They exhibit the exact distinction between fixed-depth
nullity and uniform smallness, and preserve the subsequence quantifiers.
-/

namespace CollatzFiniteWitness.FrontierA

open Filter

/-- Each fixed row eventually vanishes, while the diagonal stays one. -/
def delayedMass (k X : Nat) : Real := if X ≤ k then 1 else 0

theorem delayedMass_nonneg (k X : Nat) : 0 ≤ delayedMass k X := by
  unfold delayedMass
  split_ifs <;> norm_num

theorem delayedMass_le_one (k X : Nat) : delayedMass k X ≤ 1 := by
  unfold delayedMass
  split_ifs <;> norm_num

theorem delayedMass_monotone (X : Nat) :
    Monotone (fun k => delayedMass k X) := by
  intro k l hkl
  change delayedMass k X ≤ delayedMass l X
  by_cases hX : X ≤ k
  · have hXl : X ≤ l := le_trans hX hkl
    simp [delayedMass, hX, hXl]
  · have hk : delayedMass k X = 0 := by
      simp [delayedMass, hX]
    rw [hk]
    exact delayedMass_nonneg l X

theorem delayedMass_fixedDepthNull : FixedDepthNull delayedMass := by
  intro K ε hε X0
  refine ⟨max X0 (K + 1), le_max_left _ _, ?_⟩
  have hbound : K + 1 ≤ max X0 (K + 1) := le_max_right _ _
  have hK : ¬ max X0 (K + 1) ≤ K := by omega
  simpa [delayedMass, hK] using hε

theorem delayedMass_not_uniformSmall : ¬ UniformSmall delayedMass := by
  intro h
  obtain ⟨X, _, hX⟩ := h (1 / 2 : Real) (by norm_num) 0
  have hbad : (1 : Real) < 1 / 2 := by
    simpa [delayedMass] using hX X
  norm_num at hbad

theorem delayedMass_supMass_eq_one (X : Nat) :
    supMass delayedMass X = 1 := by
  apply le_antisymm
  · exact supMass_le_one delayedMass_le_one X
  · have h := le_supMass delayedMass_le_one X X
    simpa [delayedMass] using h

/-- Direct constant-liminf calculation using the same eventual-lower-bound
definition as the analytic bridge. -/
theorem real_liminf_const_atTop (c : Real) :
    Filter.liminf (fun _ : Nat => c) Filter.atTop = c := by
  have hmem : c ∈ {r : Real |
      ∀ᶠ (_X : Nat) in Filter.atTop, r ≤ c} := by
    exact Filter.Eventually.of_forall (fun _ => le_rfl)
  have hub : ∀ r ∈ {r : Real |
      ∀ᶠ (_X : Nat) in Filter.atTop, r ≤ c}, r ≤ c := by
    intro r hr
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hr
    exact hN N le_rfl
  rw [Filter.liminf_eq]
  apply le_antisymm
  · exact csSup_le ⟨c, hmem⟩ hub
  · exact le_csSup ⟨c, hub⟩ hmem

theorem delayedMass_liminf_sup_eq_one :
    Filter.liminf (fun X => ⨆ k, delayedMass k X) Filter.atTop = 1 := by
  have hfun : (fun X : Nat => ⨆ k, delayedMass k X) =
      (fun _ : Nat => (1 : Real)) := by
    funext X
    exact delayedMass_supMass_eq_one X
  rw [hfun]
  exact real_liminf_const_atTop 1

theorem delayedMass_not_frontierA : ¬ FrontierA delayedMass := by
  intro h
  change Filter.liminf (fun X => ⨆ k, delayedMass k X) Filter.atTop ≤
    ⨆ k, Filter.liminf (delayedMass k) Filter.atTop at h
  rw [delayedMass_liminf_sup_eq_one,
    fixedDepth_iSup_liminf_eq_zero delayedMass_nonneg
      delayedMass_fixedDepthNull] at h
  norm_num at h

theorem exists_fixedDepthNull_not_frontierA :
    ∃ a : Nat → Nat → Real,
      (∀ k X, 0 ≤ a k X) ∧
      (∀ k X, a k X ≤ 1) ∧
      (∀ X, Monotone (fun k => a k X)) ∧
      FixedDepthNull a ∧ ¬ FrontierA a := by
  exact ⟨delayedMass, delayedMass_nonneg, delayedMass_le_one,
    delayedMass_monotone, delayedMass_fixedDepthNull,
    delayedMass_not_frontierA⟩

theorem fixedDepthNull_does_not_imply_uniformSmall :
    ¬ (∀ a : Nat → Nat → Real,
      (∀ k X, 0 ≤ a k X) →
      (∀ k X, a k X ≤ 1) →
      (∀ X, Monotone (fun k => a k X)) →
      FixedDepthNull a → UniformSmall a) := by
  intro h
  exact delayedMass_not_uniformSmall
    (h delayedMass delayedMass_nonneg delayedMass_le_one
      delayedMass_monotone delayedMass_fixedDepthNull)

/-- Every sufficiently late subsequence index lies beyond a given scale. -/
def EventuallyCofinal (S : Nat → Nat) : Prop :=
  ∀ X0, ∃ j0, ∀ j, j0 ≤ j → X0 ≤ S j

theorem uniformSmall_of_cofinal_subsequence
    (a : Nat → Nat → Real) (S : Nat → Nat)
    (hS : EventuallyCofinal S)
    (hsub : UniformSmall (fun k j => a k (S j))) :
    UniformSmall a := by
  intro ε hε X0
  obtain ⟨j0, hj0⟩ := hS X0
  obtain ⟨j, hj, hsmall⟩ := hsub ε hε j0
  exact ⟨S j, hj0 j hj, hsmall⟩

/-- The residual certificate and fixed-depth input must both hold on the
same subsequence before applying the cofinal lifting theorem. -/
theorem residual_uniformSmall_of_cofinal_subsequence
    (a : Nat → Nat → Real) (S : Nat → Nat)
    (hS : EventuallyCofinal S)
    (hupper : ∀ k j, a k (S j) ≤ 1)
    (hdepth : FixedDepthNull (fun k j => a k (S j)))
    (cert : ResidualCertificate (fun k j => a k (S j))) :
    UniformSmall a := by
  apply uniformSmall_of_cofinal_subsequence a S hS
  exact residual_uniformSmall hupper hdepth cert

/-- A separate countermodel: all rows vanish on even scales. -/
def alternatingMass (_k X : Nat) : Real :=
  if X % 2 = 0 then 0 else 1

def oddSchedule (j : Nat) : Nat := 2 * j + 1

theorem alternatingMass_fixedDepthNull :
    FixedDepthNull alternatingMass := by
  intro K ε hε X0
  refine ⟨2 * (X0 + 1), ?_, ?_⟩
  · omega
  · have heven : (2 * (X0 + 1)) % 2 = 0 := by omega
    simpa [alternatingMass, heven] using hε

theorem oddSchedule_eventuallyCofinal : EventuallyCofinal oddSchedule := by
  intro X0
  refine ⟨X0, ?_⟩
  intro j hj
  unfold oddSchedule
  omega

theorem alternatingMass_subsequence_not_fixedDepthNull :
    ¬ FixedDepthNull (fun k j => alternatingMass k (oddSchedule j)) := by
  intro h
  obtain ⟨j, _, hj⟩ := h 0 (1 / 2 : Real) (by norm_num) 0
  have hodd : ¬ (2 * j + 1) % 2 = 0 := by omega
  have hbad : (1 : Real) < 1 / 2 := by
    simpa [alternatingMass, oddSchedule, hodd] using hj
  norm_num at hbad

end CollatzFiniteWitness.FrontierA
