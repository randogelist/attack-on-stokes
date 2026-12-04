import Spine.Bridges.O5_SectionMeasurability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Exact MMSM section measurability by time-occupation measures

This alternative to FiniteFrontInputs does not assume continuity of the
critical charge, continuity of the time-slice maps, or continuity of the
prefix action. It also does not require the entire weak path space to be
measurable. Only the finite-front domain and two scalar charge readouts of
the classical velocity need be Borel.

Finite-action continuation and agreement of all original weak paths on
the classical prefix are explicit native inputs. No global existence of
classical solutions, uniform admission or measure-one premise is used.

The physical Fourier charges are not replaced with truncated budgets.
Source candidate, not a native compilation receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

/-- Strict essential-infimum admission is exactly positive occupation
mass below the strict threshold. This does not require a minimizer. -/
theorem essInf_lt_iff_positive_mass {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (f : A → ℝ≥0∞) (θ : ℝ≥0∞) :
    essInf f μ < θ ↔ 0 < μ {t | f t < θ} := by
  constructor
  · intro h
    by_contra! hz
    have hz' : μ {t | f t < θ} = 0 := le_antisymm hz bot_le
    have hge : ∀ᵐ t ∂μ, θ ≤ f t := by
      rw [ae_iff]
      simpa only [not_le] using hz'
    exact (not_lt_of_ge (le_essInf_of_ae_le θ hge)) h
  · intro h
    by_contra! hn
    have hge : ∀ᵐ t ∂μ, θ ≤ f t :=
      (ae_essInf_le (f:=f) (μ:=μ)).mono (fun _ ht => hn.trans ht)
    have hz : μ {t | f t < θ} = 0 := by
      simpa only [ae_iff, not_le] using hge
    exact h.ne' hz

section Physical

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S : Type*} [MeasurableSpace S]

/-- Joint scalar Borel readouts suffice even when the unbounded spectral
charges are not continuous in the energy topology. The velocity outside
the finite-front domain can be totalized arbitrarily, measurably. -/
structure BorelFrontInputs (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (ν : ℝ) (n : ℕ) where
  domain : Set S
  domainMeasurable : MeasurableSet domain
  velocity : S → ℝ → Field M
  finiteIff : ∀ a : S, a ∈ domain ↔ ∃ p : LHPath M ν (datum a),
    action M mid ν p.1 (Icc 0 (horizon n)) < ⊤
  agreement : ∀ a ∈ domain, ∀ (p : LHPath M ν (datum a)) (t : ℝ),
    t ∈ Icc 0 (horizon n) → p.1 t = velocity a t
  jointCharge : Measurable (fun z : S × ℝ => charge (velocity z.1 z.2))
  jointMid : Measurable (fun z : S × ℝ => mid (velocity z.1 z.2))

/-- A Borel velocity and Borel charges produce the required scalar readouts. -/
def BorelFrontInputs.ofJointVelocity
    [MeasurableSpace (Field M)]
    {datum : S → Field M} {charge mid : Field M → ℝ≥0∞}
    {ν : ℝ} {n : ℕ}
    (U : Set S) (hU : MeasurableSet U) (v : S → ℝ → Field M)
    (finiteIff : ∀ a : S, a ∈ U ↔ ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤)
    (agreement : ∀ a ∈ U, ∀ (p : LHPath M ν (datum a)) (t : ℝ),
      t ∈ Icc 0 (horizon n) → p.1 t = v a t)
    (hv : Measurable (Function.uncurry v))
    (hc : Measurable charge) (hm : Measurable mid) :
    BorelFrontInputs M datum charge mid ν n :=
  ⟨U, hU, v, finiteIff, agreement, hc.comp hv, hm.comp hv⟩

variable {datum : S → Field M} {charge mid : Field M → ℝ≥0∞}
    {ν : ℝ} {n : ℕ} (W : BorelFrontInputs M datum charge mid ν n)

theorem borel_prefix_action_eq {a : S} (ha : a ∈ W.domain)
    (p : LHPath M ν (datum a)) :
    action M mid ν p.1 (Icc 0 (horizon n)) =
      action M mid ν (W.velocity a) (Icc 0 (horizon n)) := by
  unfold action
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [W.agreement a ha p t ht]

/-- The nonempty physical path family collapses to one common prefix
for the native Q supremum. The witnesses themselves need not coincide. -/
theorem Q_eq_borel_classical {a : S} (ha : a ∈ W.domain)
    (p0 : LHPath M ν (datum a)) {T : ℝ} (hT : T ≤ horizon n) :
    Q M charge ν T (datum a) =
      essInf (fun t => charge (W.velocity a t)) (volume.restrict (Ioo 0 T)) := by
  unfold Q
  have eq (p : LHPath M ν (datum a)) :
      essInf (fun t => charge (p.1 t)) (volume.restrict (Ioo 0 T)) =
        essInf (fun t => charge (W.velocity a t)) (volume.restrict (Ioo 0 T)) := by
    apply essInf_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [W.agreement a ha p t ⟨ht.1.le, ht.2.le.trans hT⟩]
  apply le_antisymm
  · exact iSup_le (fun p => (eq p).le)
  · rw [← eq p0]
    exact le_iSup (fun p : LHPath M ν (datum a) =>
      essInf (fun t => charge (p.1 t)) (volume.restrict (Ioo 0 T))) p0

/-- The time spent strictly below the critical squared threshold. -/
def entryMass (D T : ℝ) (a : S) : ℝ≥0∞ :=
  (volume.restrict (Ioo (0 : ℝ) T))
    {t | charge (W.velocity a t) < criticalThreshold D ν}

theorem measurable_entryMass (D T : ℝ) : Measurable (entryMass M W D T) := by
  let B : Set (S × ℝ) := {z | charge (W.velocity z.1 z.2) < criticalThreshold D ν}
  have hB : MeasurableSet B := measurableSet_lt W.jointCharge measurable_const
  exact measurable_measure_prodMk_left (ν := volume.restrict (Ioo 0 T)) hB

theorem measurable_prefixAction :
    Measurable (fun a => action M mid ν (W.velocity a) (Icc 0 (horizon n))) := by
  unfold action
  have hm : Measurable (fun z : S × ℝ =>
      (mid (W.velocity z.1 z.2))^2 / ENNReal.ofReal (ν^3)) :=
    (W.jointMid.pow_const 2).div measurable_const
  exact hm.lintegral_prod_right'

/-- Rational horizons are cofinal strictly below the closed prefix
horizon. The countable union is taken in the original datum space. -/
abbrev EntryIndex (n : ℕ) :=
  {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < horizon n}

def rationalEntry (D : ℝ) : Set S :=
  ⋃ q : EntryIndex n, {a | 0 < entryMass M W D (q.1 : ℝ) a}

theorem measurable_rationalEntry (D : ℝ) : MeasurableSet (rationalEntry M W D) := by
  unfold rationalEntry
  exact MeasurableSet.iUnion (fun q =>
    measurableSet_lt measurable_const (measurable_entryMass M W D (q.1 : ℝ)))

/-- The occupation mass is monotone in the time window. -/
theorem entryMass_mono (D : ℝ) (a : S) {T T' : ℝ} (h : T ≤ T') :
    entryMass M W D T a ≤ entryMass M W D T' a := by
  unfold entryMass
  have hm : MeasurableSet {t | charge (W.velocity a t) < criticalThreshold D ν} :=
    measurableSet_lt (W.jointCharge.comp measurable_prodMk_left) measurable_const
  rw [Measure.restrict_apply hm, Measure.restrict_apply hm]
  exact measure_mono (fun _ ht => ⟨ht.1, ht.2.1, ht.2.2.trans_le h⟩)

/-- Exact equality for the already compiled physical sectionSet. Both
directions keep the same datum and physical weak prefix. -/
theorem sectionSet_eq_borel_occupation (D : ℝ) (k : ℕ) :
    sectionSet M datum charge mid D ν n k =
      (W.domain ∩ rationalEntry M W D) ∩
      {a | action M mid ν (W.velocity a) (Icc 0 (horizon n)) ≤
        ENNReal.ofReal (k : ℝ)} := by
  ext a
  constructor
  · intro h
    obtain ⟨T, hT, hTN, hQ, p, hb⟩ := h
    have ha : a ∈ W.domain :=
      (W.finiteIff a).2 ⟨p, hb.trans_lt ENNReal.ofReal_lt_top⟩
    rw [Q_eq_borel_classical M W ha p hTN.le] at hQ
    have hm : 0 < entryMass M W D T a :=
      (essInf_lt_iff_positive_mass _ _ _).1 hQ
    obtain ⟨q,hqT,hqN⟩ := exists_rat_btwn hTN
    let r : EntryIndex n := ⟨q, hT.trans hqT, hqN⟩
    have hr : 0 < entryMass M W D (r.1 : ℝ) a :=
      hm.trans_le (entryMass_mono M W D a hqT.le)
    have he : a ∈ rationalEntry M W D := mem_iUnion.mpr ⟨r, hr⟩
    rw [borel_prefix_action_eq M W ha p] at hb
    exact ⟨⟨ha, he⟩, hb⟩
  · rintro ⟨⟨ha,he⟩,hb⟩
    obtain ⟨q,hq⟩ := mem_iUnion.mp he
    obtain ⟨p,_⟩ := (W.finiteIff a).1 ha
    refine ⟨(q.1 : ℝ), q.2.1, q.2.2, ?_, p, ?_⟩
    · rw [Q_eq_borel_classical M W ha p q.2.2.le]
      exact (essInf_lt_iff_positive_mass _ _ _).2 hq
    · rw [borel_prefix_action_eq M W ha p]
      exact hb

theorem sectionSet_measurable_of_borel_front (D : ℝ) (k : ℕ) :
    MeasurableSet (sectionSet M datum charge mid D ν n k) := by
  rw [sectionSet_eq_borel_occupation M W D k]
  exact (W.domainMeasurable.inter (measurable_rationalEntry M W D)).inter
    (measurableSet_le (measurable_prefixAction M W) measurable_const)

end Physical

section Handoff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S H X F Z : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (C : NativeModel M (S:=S) (H:=H) (X:=X) (F:=F) (Z:=Z))

/-- The exact hA and hS of the MMSM assembly, with weaker finite-front
inputs. No Gaussian-law modification is required. -/
theorem GGH_SECTION_MEASURABILITY_OF_BOREL_FRONTS
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (front : ∀ n : ℕ, BorelFrontInputs M (datum M C) charge mid ν n) :
    MeasurableSet (admitted M C) ∧
      ∀ n k : ℕ, MeasurableSet (sectionSet M (datum M C) charge mid D ν n k) :=
  ⟨admitted_measurable M C,
    fun n k => sectionSet_measurable_of_borel_front M (front n) D k⟩

end Handoff

#check @essInf_lt_iff_positive_mass
#check @sectionSet_eq_borel_occupation
#check @GGH_SECTION_MEASURABILITY_OF_BOREL_FRONTS

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
