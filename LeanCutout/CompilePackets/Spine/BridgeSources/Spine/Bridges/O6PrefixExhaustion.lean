import Spine.Bridges.DimensionalGGHMMSM
import Mathlib.MeasureTheory.Measure.Real

/-!
# O6: finite-prefix exhaustion under the fixed smooth data law

A-tier work candidate; no compiler receipt is implied by source publication.
The probability reduction uses cofinally bounded cutoff actions, rather
than requiring a finite supremum over all cutoffs or an eventual escape
statement. It does not choose a datum-dependent law or claim that the
nonlinear evolution preserves Gaussian independence.

The remaining PDE inputs are named: logarithmic excess estimate, fixed-law
cofinal tightness of that excess, and physical same-original-trace limit
realization. The planar energy route instead uses the native energy
inequality, with its Fourier/weak-gradient calibration explicitly supplied.
The final receiver is the existing DimensionalGGHMMSM.section_mass_one.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.O6PrefixExhaustion
open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
noncomputable section

section Probability

variable {S : Type*} [MeasurableSpace S]

/-- At each probability tolerance a finite threshold works for arbitrarily
late deterministic cutoff indices. No common subsequence is required. -/
def CofinalTight (μ : Measure S) (B : ℕ → S → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n : ℕ, ∃ j : ℕ,
    n ≤ j ∧ μ.real {a | (k : ℝ≥0∞) < B j a} ≤ ε

/-- Enough for compactness: a datum-dependent finite bound at arbitrarily
large cutoffs. This is weaker than a bound on the supremum of all cutoffs. -/
def CofinalBound (B : ℕ → S → ℝ≥0∞) (a : S) : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ B j a ≤ (k : ℝ≥0∞)

/-- Pure probability bridge, not requiring pathwise eventual escape.
Only the permanently above-threshold events are used. -/
theorem ae_cofinalBound_of_cofinalTight
    (μ : Measure S) [IsProbabilityMeasure μ] (B : ℕ → S → ℝ≥0∞)
    (ht : CofinalTight μ B) : ∀ᵐ a ∂μ, CofinalBound B a := by
  classical
  rw [ae_iff]
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_not_gt
  intro hpos
  obtain ⟨ε, hε, hgap⟩ := exists_between hpos
  obtain ⟨k, hk⟩ := ht ε hε
  let E (n : ℕ) : Set S := {a | ∀ j : ℕ, n ≤ j → (k : ℝ≥0∞) < B j a}
  have hmono : Monotone E := fun _ _ hij _ ha j hj => ha j (hij.trans hj)
  have hsub : {a | ¬ CofinalBound B a} ⊆ ⋃ n, E n := by
    intro a ha
    by_contra hn
    apply ha
    refine ⟨k, ?_⟩
    intro n
    by_contra hnone
    apply hn
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    intro j hj
    exact lt_of_not_ge (fun hb => hnone ⟨j, hj, hb⟩)
  have hbound (n : ℕ) : μ.real (E n) ≤ ε := by
    obtain ⟨j, hj, hsmall⟩ := hk n
    exact (measureReal_mono (μ := μ)
      (show E n ⊆ {a | (k : ℝ≥0∞) < B j a} from fun _ ha => ha j hj)).trans hsmall
  have hlim : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋃ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hmono)
  exact hgap.not_ge ((measureReal_mono (μ := μ) hsub).trans
    (le_of_tendsto hlim (Eventually.of_forall hbound)))

/-- A finite bound on the logarithmic excess gives a finite bound on the
physical action, even with no exponential moment under the data law.
L is the finite initial logarithmic critical energy. The deterministic
estimate on B is the separate PDE lemma. -/
theorem cofinalBound_of_logarithmic_bound
    (B : ℕ → S → ℝ≥0∞) (L : S → ℝ) (R : ℕ → S → ℝ)
    (a : S) (hL : 0 ≤ L a) (hR : ∀ j, 0 ≤ R j a)
    (hB : ∀ j, B j a ≤ ENNReal.ofReal
      (Real.exp (2 * (L a + R j a)) * (L a + R j a)))
    (hb : CofinalBound (fun j x => ENNReal.ofReal (R j x)) a) :
    CofinalBound B a := by
  obtain ⟨k, hk⟩ := hb
  let C := Real.exp (2 * (L a + (k : ℝ))) * (L a + (k : ℝ))
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨m, ?_⟩
  intro n
  obtain ⟨j, hj, hsmall⟩ := hk n
  have hsmall' : ENNReal.ofReal (R j a) ≤ ENNReal.ofReal (k : ℝ) := by
    simpa using hsmall
  have hr : R j a ≤ (k : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).mp hsmall'
  have hsum : L a + R j a ≤ L a + (k : ℝ) := add_le_add_left hr _
  have hexp : Real.exp (2 * (L a + R j a)) ≤ Real.exp (2 * (L a + (k : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hC : Real.exp (2 * (L a + R j a)) * (L a + R j a) ≤ C :=
    mul_le_mul hexp hsum (add_nonneg hL (hR j)) (Real.exp_pos _).le
  refine ⟨j, hj, (hB j).trans ?_⟩
  exact (ENNReal.ofReal_le_ofReal hC).trans (by
    simpa using ENNReal.ofReal_le_ofReal hm.le)

theorem ae_actionBound_of_logarithmic_tightness
    (μ : Measure S) [IsProbabilityMeasure μ]
    (B : ℕ → S → ℝ≥0∞) (L : S → ℝ) (R : ℕ → S → ℝ)
    (hL : ∀ a, 0 ≤ L a) (hR : ∀ j a, 0 ≤ R j a)
    (hB : ∀ j a, B j a ≤ ENNReal.ofReal
      (Real.exp (2 * (L a + R j a)) * (L a + R j a)))
    (ht : CofinalTight μ (fun j a => ENNReal.ofReal (R j a))) :
    ∀ᵐ a ∂μ, CofinalBound B a := by
  filter_upwards [ae_cofinalBound_of_cofinalTight μ _ ht] with a ha
  exact cofinalBound_of_logarithmic_bound B L R a (hL a)
    (fun j => hR j a) (fun j => hB j a) ha

end Probability

section LogarithmicEnergy

/-- Deterministic scalar calculation following the integrated critical
logarithmic energy balance. Y and Z are the squared critical and
one-derivative-higher norms; F is the fourth power of the midpoint
norm. A is the initial logarithmic energy plus viscous excess.
The log cap and normalized dissipation budget follow from the
integrated divided energy balance. This theorem establishes the
conversion into the actual quartic action without a probabilistic
exponential moment assumption. -/
theorem logarithmic_action_bound
    {ν H A : ℝ} (hν : 0 < ν)
    (Y Z F : ℝ → ℝ)
    (hY : ∀ t ∈ Icc 0 H, 0 ≤ Y t)
    (hZ : ∀ t ∈ Icc 0 H, 0 ≤ Z t)
    (hmid : ∀ t ∈ Icc 0 H, F t ≤ Y t * Z t)
    (hlog : ∀ t ∈ Icc 0 H, Real.log (1 + Y t / ν^2) ≤ A)
    (hi : IntegrableOn (fun t => Z t / (ν^2 + Y t)) (Icc 0 H))
    (hbudget : ν * (∫ t in Icc 0 H, Z t / (ν^2 + Y t)) ≤ A) :
    (∫⁻ t in Icc 0 H, ENNReal.ofReal (F t / ν^3)) ≤
      ENNReal.ofReal (Real.exp (2*A) * A) := by
  let D : ℝ → ℝ := fun t => Z t / (ν^2 + Y t)
  let C : ℝ := ν * Real.exp (2*A)
  have hc : 0 ≤ C := mul_nonneg hν.le (Real.exp_pos _).le
  have hd (t : ℝ) (ht : t ∈ Icc 0 H) : 0 ≤ D t :=
    div_nonneg (hZ t ht) (add_nonneg (sq_nonneg _) (hY t ht))
  have hdom (t : ℝ) (ht : t ∈ Icc 0 H) : F t / ν^3 ≤ C * D t := by
    have hpos : 0 < ν^2 + Y t := add_pos_of_pos_of_nonneg
      (pow_pos hν 2) (hY t ht)
    have hlogpos : 0 < 1 + Y t / ν^2 :=
      add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (hY t ht) (sq_nonneg _))
    have he := Real.exp_le_exp.mpr (hlog t ht)
    rw [Real.exp_log hlogpos] at he
    have hs := mul_le_mul_of_nonneg_right he (sq_nonneg ν)
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ hν.ne')] at hs
    have hsum : ν^2 + Y t ≤ ν^2 * Real.exp A := by
      simpa only [mul_comm] using hs
    have hb : Y t * (ν^2 + Y t) ≤ (ν^2 * Real.exp A)^2 := by
      calc
        _ ≤ (ν^2 + Y t)^2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ν]) hpos.le
        _ ≤ _ := pow_le_pow_left₀ hpos.le hsum 2
    apply (div_le_iff₀ (pow_pos hν 3)).mpr
    calc
      F t ≤ Y t * Z t := hmid t ht
      _ = (Y t * (ν^2 + Y t)) * D t := by
        dsimp only [D]
        field_simp [hpos.ne'] <;> ring
      _ ≤ (ν^2 * Real.exp A)^2 * D t := mul_le_mul_of_nonneg_right hb (hd t ht)
      _ = (C * D t) * ν^3 := by
        dsimp only [C]
        rw [show 2*A = A + A by ring, Real.exp_add]
        ring
  have hCD : IntegrableOn (fun t => C * D t) (Icc 0 H) := hi.const_mul C
  have hnn : ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ C * D t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg hc (hd t ht)
  calc
    _ ≤ ∫⁻ t in Icc 0 H, ENNReal.ofReal (C * D t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ENNReal.ofReal_le_ofReal (hdom t ht)
    _ = ENNReal.ofReal (∫ t in Icc 0 H, C * D t) :=
      (ofReal_integral_eq_lintegral_ofReal hCD hnn).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul]
      calc
        C * (∫ t in Icc 0 H, D t) =
            Real.exp (2*A) * (ν * (∫ t in Icc 0 H, D t)) := by
          dsimp only [C]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (Real.exp_pos _).le

end LogarithmicEnergy

section Physical

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

section Planar

/-- Energy-only bound for a midpoint charge satisfying the physical
kinetic/gradient interpolation inequality. In dimension two this is
the squared Hdot^(1/2) charge; its identification with the native
Fourier and weak-gradient representatives is an explicit input. -/
theorem energy_only_action_bound
    (mid : Field M → ℝ≥0∞) {ν : ℝ} (hν : 0 < ν)
    {a : Field M} (p : LHPath M ν a) {H : ℝ} (hH : 0 ≤ H)
    (calibration : ∀ᵐ t ∂volume.restrict (Icc 0 H),
      (mid (p.1 t))^2 ≤ ENNReal.ofReal (‖p.1 t‖^2 * dissip M p.2.grad t)) :
    action M mid ν p.1 (Icc 0 H) ≤
      ENNReal.ofReal (‖a‖^4 / (2 * ν^4)) := by
  let D := dissip M p.2.grad
  have hD (t : ℝ) : 0 ≤ D t :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hI (t : ℝ) : 0 ≤ ∫ r in Icc 0 t, D r := integral_nonneg hD
  have hkin (t : ℝ) (ht : 0 ≤ t) : ‖p.1 t‖^2 ≤ ‖a‖^2 := by
    have e := p.2.energy t ht
    change ‖p.1 t‖^2 + 2 * ν * (∫ r in Icc 0 t, D r) ≤ ‖a‖^2 at e
    linarith [mul_nonneg (show 0 ≤ 2 * ν by positivity) (hI t)]
  have hbudget : (∫ r in Icc 0 H, D r) ≤ ‖a‖^2 / (2 * ν) := by
    apply (le_div_iff₀ (show 0 < 2 * ν by positivity)).mpr
    have e := p.2.energy H hH
    change ‖p.1 H‖^2 + 2 * ν * (∫ r in Icc 0 H, D r) ≤ ‖a‖^2 at e
    linarith [sq_nonneg ‖p.1 H‖]
  let f : ℝ → ℝ := fun t => ‖a‖^2 * D t / ν^3
  have hi : IntegrableOn f (Icc 0 H) :=
    ((p.2.finiteDissipation H hH).const_mul (‖a‖^2)).div_const _
  have hf : ∀ᵐ t ∂volume.restrict (Icc 0 H), 0 ≤ f t :=
    ae_of_all _ (fun t => div_nonneg (mul_nonneg (sq_nonneg _) (hD t)) (by positivity))
  unfold action
  calc
    _ ≤ ∫⁻ t in Icc 0 H, ENNReal.ofReal (f t) := by
      apply lintegral_mono_ae
      filter_upwards [calibration, ae_restrict_mem measurableSet_Icc] with t hc ht
      dsimp only [f]
      rw [ENNReal.ofReal_div_of_pos (pow_pos hν 3)]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_right (hc.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hkin t ht.1) (hD t)))) _
    _ = ENNReal.ofReal (∫ t in Icc 0 H, f t) :=
      (ofReal_integral_eq_lintegral_ofReal hi hf).symm
    _ ≤ ENNReal.ofReal (‖a‖^4 / (2 * ν^4)) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [f]
      rw [integral_div, integral_const_mul]
      apply (div_le_iff₀ (pow_pos hν 3)).mpr
      calc
        ‖a‖^2 * (∫ t in Icc 0 H, D t) ≤ ‖a‖^2 * (‖a‖^2 / (2 * ν)) :=
          mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)
        _ = (‖a‖^4 / (2 * ν^4)) * ν^3 := by
          field_simp [hν.ne'] <;> ring

end Planar

variable {S : Type*} [MeasurableSpace S]

/-- All actions are taken from the physical field-valued cutoff trajectories.
A separate PDE construction must supply the actual Galerkin family. -/
def cutoffBudget (mid : Field M → ℝ≥0∞) (ν : ℝ)
    (v : ℕ → S → ℝ → Field M) (n j : ℕ) (a : S) : ℝ≥0∞ :=
  action M mid ν (v j a) (Icc 0 (horizon n))

/-- The needed native compactness/continuation property: arbitrarily late
cutoffs with the same finite bound admit a physical global LH witness
from the actual original datum, with that bound on the requested slab.
The witnesses may differ across n. No arbitrary-cutoff supremum is needed. -/
def PrefixRealization (datum : S → Field M) (mid : Field M → ℝ≥0∞)
    (ν : ℝ) (v : ℕ → S → ℝ → Field M) : Prop :=
  ∀ (a : S) (n k : ℕ),
    (∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ cutoffBudget M mid ν v n j a ≤ (k : ℝ≥0∞)) →
    ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Icc 0 (horizon n)) ≤ (k : ℝ≥0∞)

theorem O6_PREFIX_CONTROL_OF_COFINAL_TIGHTNESS
    (μ : Measure S) [IsProbabilityMeasure μ] (datum : S → Field M)
    (mid : Field M → ℝ≥0∞) (ν : ℝ) (v : ℕ → S → ℝ → Field M)
    (realization : PrefixRealization M datum mid ν v)
    (ht : ∀ n, CofinalTight μ (cutoffBudget M mid ν v n)) :
    ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤ := by
  rw [ae_all_iff]
  intro n
  filter_upwards [ae_cofinalBound_of_cofinalTight μ _ (ht n)] with a ha
  obtain ⟨k, hk⟩ := ha
  obtain ⟨p, hp⟩ := realization a n k hk
  exact ⟨p, hp.trans_lt (ENNReal.natCast_lt_top k)⟩

theorem O6_PREFIX_CONTROL_OF_LOG_EXCESS_TIGHTNESS
    (μ : Measure S) [IsProbabilityMeasure μ] (datum : S → Field M)
    (mid : Field M → ℝ≥0∞) (ν : ℝ) (v : ℕ → S → ℝ → Field M)
    (L : S → ℝ) (R : ℕ → ℕ → S → ℝ)
    (hL : ∀ a, 0 ≤ L a) (hR : ∀ n j a, 0 ≤ R n j a)
    (hB : ∀ n j a, cutoffBudget M mid ν v n j a ≤ ENNReal.ofReal
      (Real.exp (2 * (L a + R n j a)) * (L a + R n j a)))
    (realization : PrefixRealization M datum mid ν v)
    (ht : ∀ n, CofinalTight μ (fun j a => ENNReal.ofReal (R n j a))) :
    ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤ := by
  rw [ae_all_iff]
  intro n
  filter_upwards [ae_actionBound_of_logarithmic_tightness μ _
    L (R n) hL (hR n) (hB n) (ht n)] with a ha
  obtain ⟨k, hk⟩ := ha
  obtain ⟨p, hp⟩ := realization a n k hk
  exact ⟨p, hp.trans_lt (ENNReal.natCast_lt_top k)⟩

/-- Native receiving endpoint for O6, with the O1--O3 admission and
O5 measurability inputs kept separate. The fixed-law cofinal probability
bound and physical realization are not discharged by this theorem. -/
theorem O6_SECTION_EXHAUSTION_OF_COFINAL_TIGHTNESS
    (μ : Measure S) [IsProbabilityMeasure μ] (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (v : ℕ → S → ℝ → Field M)
    (qf : HilbertConclusion M charge mid D ν)
    (admissible : ∀ a : S, Admissible M (datum a))
    (measurable : ∀ n k, MeasurableSet (sectionSet M datum charge mid D ν n k))
    (realization : PrefixRealization M datum mid ν v)
    (ht : ∀ n, CofinalTight μ (cutoffBudget M mid ν v n)) :
    μ (sectionUnion M datum charge mid D ν) = 1 :=
  section_mass_one M μ datum charge mid D ν qf admissible measurable
    (O6_PREFIX_CONTROL_OF_COFINAL_TIGHTNESS M μ datum mid ν v realization ht)

end Physical

/-- The planar finite-prefix input for the exact physical midpoint
charge, for either domain, follows from weak existence and the
Fourier/weak-gradient interpolation calibration. No probability tail
hypothesis is required in dimension two. -/
theorem O6_PLANAR_PREFIX_CONTROL_OF_CALIBRATION
    (dom : Domain) {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (ν : ℝ) (hν : 0 < ν) (datum : S → Field (model 2 dom))
    (existsPath : ∀ a : S, Nonempty (LHPath (model 2 dom) ν (datum a)))
    (calibration : ∀ (a : S) (p : LHPath (model 2 dom) ν (datum a))
      (H : ℝ), 0 ≤ H → ∀ᵐ t ∂volume.restrict (Icc 0 H),
        (midpoint 2 dom (p.1 t))^2 ≤
          ENNReal.ofReal (‖p.1 t‖^2 * dissip (model 2 dom) p.2.grad t)) :
    ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath (model 2 dom) ν (datum a),
      action (model 2 dom) (midpoint 2 dom) ν p.1 (Icc 0 (horizon n)) < ⊤ := by
  apply Eventually.of_forall
  intro a n
  obtain ⟨p⟩ := existsPath a
  have hH : 0 ≤ horizon n := by unfold horizon; positivity
  exact ⟨p, (energy_only_action_bound (model 2 dom) (midpoint 2 dom)
    hν p hH (calibration a p (horizon n) hH)).trans_lt ENNReal.ofReal_lt_top⟩

#check @logarithmic_action_bound
#check @O6_PLANAR_PREFIX_CONTROL_OF_CALIBRATION
#check @ae_cofinalBound_of_cofinalTight
#check @energy_only_action_bound
#check @O6_PREFIX_CONTROL_OF_LOG_EXCESS_TIGHTNESS
#check @O6_SECTION_EXHAUSTION_OF_COFINAL_TIGHTNESS

end
end AttackOnStokes.Bridges.O6PrefixExhaustion
