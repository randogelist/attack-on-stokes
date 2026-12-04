import Spine.Bridges.O5_BorelFiniteFront
import Spine.Bridges.O5_PhysicalChargeMeasurability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.ProjIcc

/-! # O5: Borel sections by injective projection of finite-action prefixes

There is no measurable choice of a global weak path, no assumption of a
Borel maximal-lifetime function, and no separate continuous dependence
hypothesis in this route. Work in the ordinary continuous L² path space
on one compact time interval. Lusin--Souslin makes the injective trace
projection of the Borel qualifying graph Borel.

The remaining PDE identification is explicit: the finite-action graph
must capture precisely the original-trace finite-action weak prefixes,
and every competing LH path agrees there. Arbitrary pressure, gradient
and future witnesses are deliberately not included in the projection,
since their fibres need not be singletons.

The closed polynomial test locus below is suitable for the integrated
projected momentum and solenoidality constraints; identifying those
particular physical tests and proving finite-action continuation and
weak--strong uniqueness for the native Witness remain analytical work.
Source candidate; not compiled or certified by publication.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

section ClosedTests

variable {S E I : Type*} [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every bounded linear/quadratic test with continuous initial term
is a continuous scalar residual. No bound uniform over tests is needed. -/
theorem continuous_quadraticTest
    (A : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : S → ℝ) (hc : Continuous c) :
    Continuous (fun z : S × E => A z.2 + B z.2 z.2 + c z.1) := by
  have hA := A.continuous.comp continuous_snd
  have hB : Continuous (fun z : S × E => B z.2 z.2) :=
    (B.continuous.comp continuous_snd).clm_apply continuous_snd
  exact (hA.add hB).add (hc.comp continuous_fst)

/-- Even uncountably many continuous test equations form a closed
locus. Thus no measurable enumeration of the tests is required. -/
theorem isClosed_quadraticTests
    (A : I → E →L[ℝ] ℝ) (B : I → E →L[ℝ] E →L[ℝ] ℝ)
    (c : I → S → ℝ) (hc : ∀ i, Continuous (c i)) :
    IsClosed {z : S × E | ∀ i, A i z.2 + B i z.2 z.2 + c i z.1 = 0} := by
  have he : {z : S × E | ∀ i, A i z.2 + B i z.2 z.2 + c i z.1 = 0} =
      ⋂ i, {z : S × E | A i z.2 + B i z.2 z.2 + c i z.1 = 0} := by
    ext z
    simp
  rw [he]
  exact isClosed_iInter fun i =>
    isClosed_eq (continuous_quadraticTest (A i) (B i) (c i) (hc i)) continuous_const

end ClosedTests

section Prefix

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

private theorem horizon_nonnegative (n : ℕ) : 0 ≤ horizon n := by
  unfold horizon
  positivity

abbrev PrefixPath (n : ℕ) := C(Icc (0 : ℝ) (horizon n), Field M)

local instance horizonCompact (n : ℕ) : CompactSpace (Icc (0 : ℝ) (horizon n)) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

local instance prefixMeasurable (n : ℕ) : MeasurableSpace (PrefixPath M n) := borel _
local instance prefixBorel (n : ℕ) : BorelSpace (PrefixPath M n) := ⟨rfl⟩

/-- Only the closed physical prefix matters. The totalization is
constant beyond its endpoints and agrees exactly on the window. -/
def extendPath {n : ℕ} (u : PrefixPath M n) (t : ℝ) : Field M :=
  u (projIcc 0 (horizon n) (horizon_nonnegative n) t)

theorem extendPath_on_window {n : ℕ} (u : PrefixPath M n) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) (horizon n)) :
    extendPath M u t = u ⟨t, ht⟩ := by
  unfold extendPath
  rw [projIcc_of_mem _ ht]

theorem continuous_extendPath (n : ℕ) :
    Continuous (fun z : PrefixPath M n × ℝ => extendPath M z.1 z.2) :=
  continuous_eval.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))

variable [SecondCountableTopology (Field M)]
    [MeasurableSpace (Field M)] [BorelSpace (Field M)]

private theorem prefix_standardBorel (n : ℕ) : StandardBorelSpace (PrefixPath M n) := by
  letI : PolishSpace (PrefixPath M n) := inferInstance
  infer_instance

def pathCost {n : ℕ} (mid : Field M → ℝ≥0∞) (ν : ℝ) (u : PrefixPath M n) : ℝ≥0∞ :=
  action M mid ν (extendPath M u) (Icc 0 (horizon n))

theorem measurable_pathCost (n : ℕ) (mid : Field M → ℝ≥0∞)
    (hm : Measurable mid) (ν : ℝ) :
    Measurable (pathCost M (n:=n) mid ν) := by
  unfold pathCost action
  have h : Measurable (fun z : PrefixPath M n × ℝ =>
      (mid (extendPath M z.1 z.2))^2 / ENNReal.ofReal (ν^3)) :=
    ((hm.comp (continuous_extendPath M n).measurable).pow_const 2).div measurable_const
  exact h.lintegral_prod_right'

def pathEntryMass {n : ℕ} (charge : Field M → ℝ≥0∞) (D ν T : ℝ)
    (u : PrefixPath M n) : ℝ≥0∞ :=
  (volume.restrict (Ioo 0 T)) {t | charge (extendPath M u t) < criticalThreshold D ν}

theorem measurable_pathEntryMass (n : ℕ) (charge : Field M → ℝ≥0∞)
    (hc : Measurable charge) (D ν T : ℝ) :
    Measurable (pathEntryMass M (n:=n) charge D ν T) := by
  let B : Set (PrefixPath M n × ℝ) :=
    {z | charge (extendPath M z.1 z.2) < criticalThreshold D ν}
  have hB : MeasurableSet B :=
    measurableSet_lt (hc.comp (continuous_extendPath M n).measurable) measurable_const
  exact measurable_measure_prodMk_left (ν := volume.restrict (Ioo 0 T)) hB

theorem pathEntryMass_mono {n : ℕ} (charge : Field M → ℝ≥0∞)
    (hc : Measurable charge) (D ν : ℝ) (u : PrefixPath M n)
    {T T' : ℝ} (h : T ≤ T') :
    pathEntryMass M charge D ν T u ≤ pathEntryMass M charge D ν T' u := by
  unfold pathEntryMass
  have ht : Measurable (fun t : ℝ => charge (extendPath M u t)) :=
    (hc.comp (continuous_extendPath M n).measurable).comp
      (measurable_const.prodMk measurable_id)
  have hB : MeasurableSet {t | charge (extendPath M u t) < criticalThreshold D ν} :=
    measurableSet_lt ht measurable_const
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact measure_mono (fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le h⟩)

def pathEntry {n : ℕ} (charge : Field M → ℝ≥0∞) (D ν : ℝ) : Set (PrefixPath M n) :=
  ⋃ q : EntryIndex n, {u | 0 < pathEntryMass M charge D ν (q.1 : ℝ) u}

theorem measurable_pathEntry (n : ℕ) (charge : Field M → ℝ≥0∞)
    (hc : Measurable charge) (D ν : ℝ) :
    MeasurableSet (pathEntry M (n:=n) charge D ν) := by
  unfold pathEntry
  exact MeasurableSet.iUnion fun q =>
    measurableSet_lt measurable_const (measurable_pathEntryMass M n charge hc D ν q.1)

variable {S : Type*} [MeasurableSpace S]
    (datum : S → Field M) (mid : Field M → ℝ≥0∞) (ν : ℝ) (n : ℕ)

def finitePrefixGraph (R : Set (S × PrefixPath M n)) : Set (S × PrefixPath M n) :=
  R ∩ {z | pathCost M mid ν z.2 < ⊤}

/-- The exact native obligations, after removing all measurable-flow
assumptions. R can be given by a closed system of physical test
equations and any further Borel constraints. Only finite-action
members of R are required to be genuine weak prefixes. -/
structure PrefixCalibration (R : Set (S × PrefixPath M n)) : Prop where
  realizes : ∀ a u, (a,u) ∈ finitePrefixGraph M mid ν n R →
    ∃ p : LHPath M ν (datum a), ∀ t ∈ Icc 0 (horizon n),
      p.1 t = extendPath M u t
  agrees : ∀ a u, (a,u) ∈ finitePrefixGraph M mid ν n R →
    ∀ (p : LHPath M ν (datum a)) (t : ℝ), t ∈ Icc 0 (horizon n) →
      p.1 t = extendPath M u t
  captures : ∀ a (p : LHPath M ν (datum a)),
    action M mid ν p.1 (Icc 0 (horizon n)) < ⊤ →
      ∃ u : PrefixPath M n, (a,u) ∈ R ∧
        ∀ t ∈ Icc 0 (horizon n), p.1 t = extendPath M u t

theorem action_eq_pathCost {a : S} {u : PrefixPath M n}
    (p : LHPath M ν (datum a))
    (h : ∀ t ∈ Icc 0 (horizon n), p.1 t = extendPath M u t) :
    action M mid ν p.1 (Icc 0 (horizon n)) = pathCost M mid ν u := by
  unfold pathCost action
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [h t ht]

variable {R : Set (S × PrefixPath M n)}
    (N : PrefixCalibration M datum mid ν n R)

/-- Distinct witnesses or continuations beyond H are allowed, but the
continuous finite-action velocity prefix is unique. -/
theorem finitePrefixGraph_trace_inj :
    Set.InjOn (Prod.fst : S × PrefixPath M n → S) (finitePrefixGraph M mid ν n R) := by
  rintro ⟨a,u⟩ hu ⟨b,v⟩ hv hab
  change a = b at hab
  subst b
  obtain ⟨p,hp⟩ := N.realizes a u hu
  apply Prod.ext rfl
  apply ContinuousMap.ext
  intro t
  have h := (hp t.1 t.2).symm.trans (N.agrees a v hv p t.1 t.2)
  simpa only [extendPath_on_window M u t.1 t.2, extendPath_on_window M v t.1 t.2] using h

theorem Q_eq_prefixGraph (charge : Field M → ℝ≥0∞)
    {a : S} {u : PrefixPath M n} (hu : (a,u) ∈ finitePrefixGraph M mid ν n R)
    (p0 : LHPath M ν (datum a)) {T : ℝ} (hT : T ≤ horizon n) :
    Q M charge ν T (datum a) =
      essInf (fun t => charge (extendPath M u t)) (volume.restrict (Ioo 0 T)) := by
  unfold Q
  have eq (p : LHPath M ν (datum a)) :
      essInf (fun t => charge (p.1 t)) (volume.restrict (Ioo 0 T)) =
        essInf (fun t => charge (extendPath M u t)) (volume.restrict (Ioo 0 T)) := by
    apply essInf_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [N.agrees a u hu p t ⟨ht.1.le, ht.2.le.trans hT⟩]
  apply le_antisymm
  · exact iSup_le (fun p => (eq p).le)
  · rw [← eq p0]
    exact le_iSup (fun p : LHPath M ν (datum a) =>
      essInf (fun t => charge (p.1 t)) (volume.restrict (Ioo 0 T))) p0

def qualifyingPrefixGraph (charge : Field M → ℝ≥0∞) (D : ℝ)
    (k : ℕ) (R : Set (S × PrefixPath M n)) : Set (S × PrefixPath M n) :=
  (finitePrefixGraph M mid ν n R ∩
    (Prod.snd ⁻¹' pathEntry M (n:=n) charge D ν)) ∩
    {z | pathCost M mid ν z.2 ≤ ENNReal.ofReal (k : ℝ)}

theorem qualifyingPrefixGraph_measurable (charge : Field M → ℝ≥0∞)
    (hc : Measurable charge) (hm : Measurable mid) (hR : MeasurableSet R)
    (D : ℝ) (k : ℕ) :
    MeasurableSet (qualifyingPrefixGraph M mid ν n charge D k R) := by
  have hcost := (measurable_pathCost M n mid hm ν).comp
    (measurable_snd : Measurable (Prod.snd : S × PrefixPath M n → PrefixPath M n))
  exact ((hR.inter (measurableSet_lt hcost measurable_const)).inter
    (measurable_snd (measurable_pathEntry M n charge hc D ν))).inter
    (measurableSet_le hcost measurable_const)

/-- Exact equality to the old physical MMSM section, not a new
regularity event. It uses no Borel choice of a weak trajectory. -/
theorem sectionSet_eq_prefixGraph_image (charge : Field M → ℝ≥0∞)
    (hc : Measurable charge) (D : ℝ) (k : ℕ) :
    sectionSet M datum charge mid D ν n k =
      Prod.fst '' qualifyingPrefixGraph M mid ν n charge D k R := by
  ext a
  constructor
  · rintro ⟨T,hT,hTN,hQ,p,hb⟩
    have hfin := hb.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨u,hu,hp⟩ := N.captures a p hfin
    have he := action_eq_pathCost M datum mid ν n p hp
    have hg : (a,u) ∈ finitePrefixGraph M mid ν n R :=
      ⟨hu, he ▸ hfin⟩
    rw [Q_eq_prefixGraph M datum mid ν n N charge hg p hTN.le] at hQ
    have hmass : 0 < pathEntryMass M charge D ν T u :=
      (essInf_lt_iff_positive_mass _ _ _).mp hQ
    obtain ⟨q,hqT,hqN⟩ := exists_rat_btwn hTN
    let r : EntryIndex n := ⟨q, hT.trans hqT, hqN⟩
    have hr : 0 < pathEntryMass M charge D ν (r.1 : ℝ) u :=
      hmass.trans_le (pathEntryMass_mono M charge hc D ν u hqT.le)
    have hent : u ∈ pathEntry M charge D ν := mem_iUnion.mpr ⟨r, hr⟩
    exact ⟨(a,u), ⟨⟨hg,hent⟩,he ▸ hb⟩,rfl⟩
  · rintro ⟨⟨b,u⟩,⟨⟨hg,hentry⟩,hbudget⟩,rfl⟩
    obtain ⟨p,hp⟩ := N.realizes b u hg
    obtain ⟨q,hq⟩ := mem_iUnion.mp hentry
    refine ⟨(q.1 : ℝ),q.2.1,q.2.2,?_,p,?_⟩
    · rw [Q_eq_prefixGraph M datum mid ν n N charge hg p q.2.2.le]
      exact (essInf_lt_iff_positive_mass _ _ _).mpr hq
    · rw [action_eq_pathCost M datum mid ν n p hp]
      exact hbudget

/-- O5 Borel projection: the physical initial trace is injective on
finite-action continuous prefixes, so the image of its Borel
qualifying graph is Borel by Lusin--Souslin. -/
theorem GGH_SECTION_MEASURABILITY_OF_UNIQUE_PREFIX_GRAPH
    [StandardBorelSpace S] [MeasurableSpace.CountablySeparated S]
    (charge : Field M → ℝ≥0∞) (hc : Measurable charge)
    (hm : Measurable mid) (hR : MeasurableSet R) (D : ℝ) (k : ℕ) :
    MeasurableSet (sectionSet M datum charge mid D ν n k) := by
  letI : StandardBorelSpace (PrefixPath M n) := prefix_standardBorel M n
  rw [sectionSet_eq_prefixGraph_image M datum mid ν n N charge hc D k]
  apply (qualifyingPrefixGraph_measurable M mid ν n charge hc hm hR D k).image_of_measurable_injOn
    measurable_fst
  exact (finitePrefixGraph_trace_inj M datum mid ν n N).mono
    (fun _ hz => hz.1.1)

end Prefix

#check @isClosed_quadraticTests
#check @sectionSet_eq_prefixGraph_image
#check @GGH_SECTION_MEASURABILITY_OF_UNIQUE_PREFIX_GRAPH

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
