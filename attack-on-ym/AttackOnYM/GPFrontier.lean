import AttackOnYM.CanonicalGPScales
import AttackOnYM.ReducedCapstone
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The threshold frontier needs neither a supplied scale sequence, a
whole-tail event-mass bound, nor quadratic persistence. Only arbitrarily
small normalized joint-law defects at a fixed physical time are needed.
The family must still be identified with the actual physical GP observable;
this identification and the cofinal dynamical estimate remain OPEN.
Prepared source, not a native work pass. -/
set_option autoImplicit false
open MeasureTheory

namespace AttackOnYM
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Y : YMTransfer H} {X : Type v} [MeasurableSpace X]

noncomputable section

/-- Bounded measurable readout at the indicated spectral scale. Actual
curvature/continuum identification is not supplied by these fields. -/
structure GPObservableFamily (X : Type v) [MeasurableSpace X] where
  readout : ℝ → X → ℝ
  readout_measurable : ∀ a : ℝ, Measurable (readout a)
  readout_range : ∀ (a : ℝ) (x : X), 0 ≤ readout a x ∧ readout a x ≤ 1

/-- Universal threshold inequality, with no small-set hypothesis. -/
theorem gp_threshold_escape_bound (M : YMMarkovInterface Y X)
    (f : X → ℝ) (hf : Measurable f) (hr : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1)
    (e : ℝ) :
    let S : Set X := {x | 1 - e ≤ f x}
    M.escapeMass S * e ≤
      ∫ z in S ×ˢ (Set.univ : Set X), (1 - f z.2) ∂M.jointLaw := by
  intro S
  let V : Set (X × X) := S ×ˢ Sᶜ
  let R : Set (X × X) := S ×ˢ (Set.univ : Set X)
  let g : X × X → ℝ := fun z => 1 - f z.2
  letI : IsFiniteMeasure M.jointLaw := ⟨by
    rw [M.joint_probability]
    exact ENNReal.one_lt_top⟩
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  have hV : MeasurableSet V := hS.prod hS.compl
  have hg : Measurable g := measurable_const.sub (hf.comp measurable_snd)
  have hrange (z : X × X) : 0 ≤ g z ∧ g z ≤ 1 := by
    have hz := hr z.2
    dsimp [g]
    constructor <;> linarith [hz.1, hz.2]
  have hgi : Integrable g M.jointLaw :=
    Integrable.of_mem_Icc 0 1 hg.aemeasurable (Filter.Eventually.of_forall hrange)
  have hlower : ∀ z ∈ V, e ≤ g z := by
    intro z hz
    have hnot : ¬ 1 - e ≤ f z.2 := hz.2
    have hlt : f z.2 < 1 - e := lt_of_not_ge hnot
    dsimp [g]
    linarith
  have hstep : M.jointLaw.real V * e ≤ ∫ z in V, g z ∂M.jointLaw := by
    simpa only [smul_eq_mul] using
      (setIntegral_ge_of_const_le (μ := M.jointLaw) (s := V)
        (c := e) hV (measure_ne_top M.jointLaw V) hlower hgi.integrableOn)
  have hsub : V ⊆ R := fun z hz => ⟨hz.1, Set.mem_univ _⟩
  have hmono : (∫ z in V, g z ∂M.jointLaw) ≤
      ∫ z in R, g z ∂M.jointLaw :=
    integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Filter.Eventually.of_forall (fun z => (hrange z).1)) hgi.integrableOn
  simpa only [YMMarkovInterface.escapeMass, V, R, g, measureReal_def]
    using hstep.trans hmono

def canonicalGPEvent {d : ObstructedDatum} (W : FouriermanWitness d)
    (a0 : ℝ) (O : GPObservableFamily X) (n : ℕ) : Set X :=
  {x | 1 - canonicalGPTolerance W a0 n ≤ O.readout (canonicalGPScale W a0 n) x}

def canonicalGPJointDefect {d : ObstructedDatum} (W : FouriermanWitness d)
    (a0 : ℝ) (O : GPObservableFamily X) (M : YMMarkovInterface Y X)
    (n : ℕ) : ℝ :=
  ∫ z in canonicalGPEvent W a0 O n ×ˢ (Set.univ : Set X),
    (1 - O.readout (canonicalGPScale W a0 n) z.2) ∂M.jointLaw

/-- The remaining cofinal physical estimate. No new axiom is declared.
The normalization is exact even when the admitted event probabilities
tend to zero or one. Requiring it only cofinally is weaker than a
whole-tail O(epsilon²) conditional defect estimate. -/
def CofinalGPJointDefect {d : ObstructedDatum} (W : FouriermanWitness d)
    (a0 : ℝ) (O : GPObservableFamily X) (M : YMMarkovInterface Y X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    0 < M.eventMass (canonicalGPEvent W a0 O n) ∧
    M.eventMass (canonicalGPEvent W a0 O n) < 1 ∧
    canonicalGPJointDefect W a0 O M n <
      δ * canonicalGPTolerance W a0 n *
        (M.eventMass (canonicalGPEvent W a0 O n) *
          (1 - M.eventMass (canonicalGPEvent W a0 O n)))

/-- Conditional receiving theorem with a canonically selected scale. -/
theorem gap_collapse_of_cofinal_GP_joint_defect
    {d : ObstructedDatum} (W : FouriermanWitness d)
    {a0 : ℝ} (ha0 : 0 < a0) (O : GPObservableFamily X)
    (M : YMMarkovInterface Y X) (hF : CofinalGPJointDefect W a0 O M) :
    Y.MassGapObstruction := by
  apply M.no_mass_gap_of_small_conductance
  intro δ hδ
  obtain ⟨n, _, hp, hp1, hi⟩ := hF δ hδ 0
  let S := canonicalGPEvent W a0 O n
  let e := canonicalGPTolerance W a0 n
  let p := M.eventMass S
  let q := M.escapeMass S
  have he : 0 < e := canonicalGPTolerance_pos W ha0 n
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (O.readout_measurable _)
  have hq : q * e ≤ canonicalGPJointDefect W a0 O M n := by
    exact gp_threshold_escape_bound M
      (O.readout (canonicalGPScale W a0 n)) (O.readout_measurable _)
      (O.readout_range _) e
  have hs : q * e < (δ * (p * (1 - p))) * e := by
    calc
      _ ≤ canonicalGPJointDefect W a0 O M n := hq
      _ < δ * e * (p * (1 - p)) := hi
      _ = _ := by ring
  have hq' : q < δ * (p * (1 - p)) := by
    by_contra hb
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt hb) he.le)) hs
  have hcond : M.conductance S < δ := by
    change q / (p * (1 - p)) < δ
    exact (div_lt_iff₀ (mul_pos hp (sub_pos.mpr hp1))).mpr hq'
  exact ⟨S, hS, hp, hp1, hcond⟩

/-- New capstone: the only declared research axiom remains literal NSE_B
failure. The physical realization, actual observable identification and
cofinal estimate are still explicit obligations, not proved by the axiom. -/
theorem NSE_YM_COFINAL_GP_GAP_COLLAPSE
    (M : YMMarkovInterface Y X) (O : GPObservableFamily X)
    {a0 : ℝ} (ha0 : 0 < a0)
    (hF : CofinalGPJointDefect selectedFouriermanWitness a0 O M) :
    Y.MassGapObstruction :=
  gap_collapse_of_cofinal_GP_joint_defect selectedFouriermanWitness ha0 O M hF

end
end AttackOnYM
