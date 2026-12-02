import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prod

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
open scoped NNReal

namespace Measureman
universe u

private theorem map_ac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} (h : μ ≪ ν) {f : X → Y} (hf : Measurable f) :
    μ.map f ≪ ν.map f := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_
  rw [Measure.map_apply hf hs] at hnull ⊢
  exact h hnull

private theorem gaussian_ac {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    gaussianReal 0 v ≪ gaussianReal 0 w :=
  (gaussianReal_absolutelyContinuous 0 hv).trans
    (gaussianReal_absolutelyContinuous' 0 hw)

/-- A positive variance change in one independent real coordinate leaves the
null sets of the synthesized law unchanged. The tail law is arbitrary. -/
theorem gaussianCoordinateChange
    {Tail Data : Type*} [MeasurableSpace Tail] [MeasurableSpace Data]
    (tail : Measure Tail) [SFinite tail]
    {assemble : ℝ × Tail → Data} (hassemble : Measurable assemble)
    {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    ((gaussianReal 0 v).prod tail).map assemble ≪
        ((gaussianReal 0 w).prod tail).map assemble ∧
      ((gaussianReal 0 w).prod tail).map assemble ≪
        ((gaussianReal 0 v).prod tail).map assemble := by
  have htail : tail ≪ tail := Measure.AbsolutelyContinuous.rfl
  exact ⟨map_ac ((gaussian_ac hv hw).prod htail) hassemble,
    map_ac ((gaussian_ac hw hv).prod htail) hassemble⟩

/-- A finite real Gaussian block followed by a tail, in product order. -/
def Coordinates (Tail : Type u) : ℕ → Type u
  | 0 => Tail
  | n + 1 => ℝ × Coordinates Tail n

instance {Tail : Type*} [MeasurableSpace Tail] (n : ℕ) :
    MeasurableSpace (Coordinates Tail n) := by
  induction n with
  | zero => exact ‹MeasurableSpace Tail›
  | succ n ih =>
    letI : MeasurableSpace (Coordinates Tail n) := ih
    exact (inferInstance : MeasurableSpace (ℝ × Coordinates Tail n))

noncomputable def coordinateLaw {Tail : Type*} [MeasurableSpace Tail]
    (tail : Measure Tail) [IsProbabilityMeasure tail] :
    (n : ℕ) → (ℕ → ℝ≥0) → Measure (Coordinates Tail n)
  | 0, _ => tail
  | n + 1, v => (gaussianReal 0 (v n)).prod (coordinateLaw tail n v)

instance {Tail : Type*} [MeasurableSpace Tail] (tail : Measure Tail)
    [IsProbabilityMeasure tail] (n : ℕ) (v : ℕ → ℝ≥0) :
    IsProbabilityMeasure (coordinateLaw tail n v) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure tail›
  | succ n ih =>
    let := ih
    exact (inferInstance : IsProbabilityMeasure
      ((gaussianReal 0 (v n)).prod (coordinateLaw tail n v)))

private theorem coordinateLaw_ac {Tail : Type*} [MeasurableSpace Tail]
    (tail : Measure Tail) [IsProbabilityMeasure tail] (n : ℕ) {v w : ℕ → ℝ≥0}
    (hv : ∀ i < n, v i ≠ 0) (hw : ∀ i < n, w i ≠ 0) :
    coordinateLaw tail n v ≪ coordinateLaw tail n w := by
  induction n with
  | zero => exact Measure.AbsolutelyContinuous.rfl
  | succ n ih =>
    have hhead := gaussian_ac (hv n (Nat.lt_succ_self n)) (hw n (Nat.lt_succ_self n))
    have htail := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi)) (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    exact hhead.prod htail

/-- Changing finitely many positive independent Gaussian variances preserves
null sets after adjoining an unchanged tail and assembling the datum. -/
theorem gaussianBlockChange {Tail Data : Type*} [MeasurableSpace Tail]
    [MeasurableSpace Data] (tail : Measure Tail) [IsProbabilityMeasure tail]
    (n : ℕ) {v w : ℕ → ℝ≥0} (hv : ∀ i < n, v i ≠ 0) (hw : ∀ i < n, w i ≠ 0)
    {assemble : Coordinates Tail n → Data} (hassemble : Measurable assemble) :
    (coordinateLaw tail n v).map assemble ≪ (coordinateLaw tail n w).map assemble ∧
      (coordinateLaw tail n w).map assemble ≪ (coordinateLaw tail n v).map assemble :=
  ⟨map_ac (coordinateLaw_ac tail n hv hw) hassemble,
    map_ac (coordinateLaw_ac tail n hw hv) hassemble⟩

/-- The compact-segment reduction bounds the bad-data probability by the
three failures, even when the events are dependent. -/
theorem compactSegmentFailureBound {X : Type*} [MeasurableSpace X]
    (law : Measure X) {event annulus retained tail : Set X}
    (h : annulus ∩ retained ∩ tail ⊆ event) :
    law eventᶜ ≤ law annulusᶜ + law retainedᶜ + law tailᶜ := by
  have hsubset : eventᶜ ⊆ (annulus ∩ retained ∩ tail)ᶜ :=
    Set.compl_subset_compl.mpr h
  rw [Set.compl_inter, Set.compl_inter] at hsubset
  calc
    law eventᶜ ≤ law ((annulusᶜ ∪ retainedᶜ) ∪ tailᶜ) := measure_mono hsubset
    _ ≤ law (annulusᶜ ∪ retainedᶜ) + law tailᶜ := measure_union_le _ _
    _ ≤ law annulusᶜ + law retainedᶜ + law tailᶜ :=
      add_le_add_left (measure_union_le _ _) _

/-- If each failure probability vanishes, the varying law gives successful
data asymptotically full mass. The parameter filter can be atTop on ℝ. -/
theorem tendsto_measure_of_compactSegment {I X : Type*} [MeasurableSpace X]
    {l : Filter I} (law : I → Measure X) [∀ i, IsProbabilityMeasure (law i)]
    (event annulus retained tail : I → Set X)
    (hmeas : ∀ i, MeasurableSet (event i))
    (hcover : ∀ᶠ i in l, annulus i ∩ retained i ∩ tail i ⊆ event i)
    (hannulus : Tendsto (fun i => law i (annulus i)ᶜ) l (𝓝 0))
    (hretained : Tendsto (fun i => law i (retained i)ᶜ) l (𝓝 0))
    (htail : Tendsto (fun i => law i (tail i)ᶜ) l (𝓝 0)) :
    Tendsto (fun i => law i (event i)) l (𝓝 1) := by
  have hsum : Tendsto
      (fun i => law i (annulus i)ᶜ + law i (retained i)ᶜ + law i (tail i)ᶜ)
      l (𝓝 0) := by
    simpa using (hannulus.add hretained).add htail
  have hfailure : Tendsto (fun i => law i (event i)ᶜ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le)
      (hcover.mono fun i hi => compactSegmentFailureBound (law i) hi)
  have heq (i : I) : law i (event i) = 1 - law i (event i)ᶜ := by
    simpa using (measure_compl (μ := law i) (hmeas i).compl (measure_ne_top _ _))
  simp_rw [heq]
  simpa [Function.comp_def] using ((ENNReal.continuous_sub_left (a := 1) (by simp)).tendsto 0).comp hfailure

/-- The annuli expand to the complement of zero. This applies to the norm
of a finite real Gaussian block as soon as its radial law has no atom at zero. -/
theorem tendsto_measure_radialAnnuli (law : Measure ℝ) [IsProbabilityMeasure law]
    (hzero : law {0} = 0) :
    Tendsto (fun n : ℕ => law {x | 1 ≤ ((n : ℝ) + 1) * |x| ∧ |x| ≤ (n : ℝ) + 1})
      atTop (𝓝 1) := by
  let annulus (n : ℕ) : Set ℝ :=
    {x | 1 ≤ ((n : ℝ) + 1) * |x| ∧ |x| ≤ (n : ℝ) + 1}
  have hmono : Monotone annulus := by
    intro n m hnm x hx
    have hc : (n : ℝ) + 1 ≤ (m : ℝ) + 1 :=
      add_le_add_left (Nat.cast_le.mpr hnm) _
    exact ⟨hx.1.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg x)), hx.2.trans hc⟩
  have hunion : (⋃ n, annulus n) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn⟩ rfl
      have hh := hn.1
      simp at hh
      exact (not_le_of_gt zero_lt_one) hh
    · intro hx
      have hpos : 0 < |x| := abs_pos.mpr hx
      obtain ⟨n, hn⟩ := exists_nat_ge (max |x| (1 / |x|))
      have hlarge : max |x| (1 / |x|) ≤ (n : ℝ) + 1 := by linarith
      exact ⟨n, (div_le_iff₀ hpos).mp ((le_max_right _ _).trans hlarge),
        (le_max_left _ _).trans hlarge⟩
  have hmass : law (⋃ n, annulus n) = 1 := by
    rw [hunion, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), hzero]
    simp
  simpa [Function.comp_def, hmass, annulus] using
    (tendsto_measure_iUnion_atTop (μ := law) hmono)

/-- A nondegenerate real Gaussian gives asymptotically full mass to the
radial annuli used before rescaling the chosen coordinate. -/
theorem tendsto_gaussian_radialAnnuli {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun n : ℕ =>
      gaussianReal 0 v {x | 1 ≤ ((n : ℝ) + 1) * |x| ∧ |x| ≤ (n : ℝ) + 1})
      atTop (𝓝 1) := by
  let := nullSingletonClass_gaussianReal (μ := 0) hv
  exact tendsto_measure_radialAnnuli _ (measure_singleton 0)

/-- A compact set of successful reference data tolerates two perturbations
from the same open zero-neighborhood. -/
theorem exists_compactSegmentPerturbation {X : Type*} [TopologicalSpace X]
    [AddMonoid X] [ContinuousAdd X] {segment success : Set X}
    (hsegment : IsCompact segment) (hsuccess : IsOpen success)
    (hinside : segment ⊆ success) :
    ∃ W : Set X, IsOpen W ∧ (0 : X) ∈ W ∧
      ∀ x ∈ segment, ∀ y ∈ W, ∀ z ∈ W, x + (y + z) ∈ success := by
  let addition : X × X → X := fun p => p.1 + p.2
  have hadd : Continuous addition := continuous_fst.add continuous_snd
  have enlarge {S U : Set X} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
      ∃ V : Set X, IsOpen V ∧ (0 : X) ∈ V ∧
        ∀ x ∈ S, ∀ t ∈ V, x + t ∈ U := by
    have hprod : S ×ˢ ({0} : Set X) ⊆ addition ⁻¹' U := by
      intro p hp
      have hp0 : p.2 = 0 := hp.2
      simpa [addition, hp0] using hSU hp.1
    obtain ⟨L, V, _, hV, hSL, h0V, hLV⟩ :=
      generalized_tube_lemma hS isCompact_singleton (hU.preimage hadd) hprod
    exact ⟨V, hV, h0V (Set.mem_singleton 0), fun x hx t ht => hLV (show (x, t) ∈ L ×ˢ V from ⟨hSL hx, ht⟩)⟩
  obtain ⟨V, hV, h0V, hSV⟩ := enlarge hsegment hsuccess hinside
  have hprod : ({0} : Set X) ×ˢ ({0} : Set X) ⊆ addition ⁻¹' V := by
    intro p hp
    have hx : p.1 = 0 := hp.1
    have hy : p.2 = 0 := hp.2
    simpa [addition, hx, hy] using h0V
  obtain ⟨L, R, hL, hR, h0L, h0R, hLR⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_singleton (hV.preimage hadd) hprod
  refine ⟨L ∩ R, hL.inter hR, ⟨h0L (Set.mem_singleton 0), h0R (Set.mem_singleton 0)⟩, ?_⟩
  exact fun x hx y hy z hz => hSV x hx _ (hLR (show (y, z) ∈ L ×ˢ R from ⟨hy.1, hz.2⟩))

/-- The two closed amplitude intervals give a compact reference set in
either data topology. -/
theorem isCompact_signedAmplitude {X : Type*} [TopologicalSpace X]
    {trajectory : ℝ → X} (htrajectory : Continuous trajectory) (A B : ℝ) :
    IsCompact (trajectory '' (Set.Icc (-B) (-A) ∪ Set.Icc A B)) :=
  (isCompact_Icc.union isCompact_Icc).image htrajectory

/-- Global regularity is the intersection of the finite-time open data
sets. Intersecting with the two strict size conditions gives a Borel
event. -/
theorem measurableSet_jointRegularity {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (existsPast : ℕ → Set X)
    (hopen : ∀ n, IsOpen (existsPast n)) {energy critical : X → ℝ}
    (henergy : Continuous energy) (hcritical : Continuous critical) (R : ℝ) :
    MeasurableSet ((⋂ n, existsPast n) ∩ {x | R < energy x} ∩ {x | R < critical x}) :=
  ((MeasurableSet.iInter fun n => (hopen n).measurableSet).inter
    (isOpen_lt continuous_const henergy).measurableSet).inter
    (isOpen_lt continuous_const hcritical).measurableSet

/-- An almost surely converging tail leaves any open neighborhood of
its limit with vanishing probability. -/
theorem tendsto_tailFailure {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (law : Measure Ω)
    [IsProbabilityMeasure law] (tail : ℕ → Ω → X) (hmap : ∀ n, Measurable (tail n))
    {a : X} (hconv : ∀ᵐ ω ∂law, Tendsto (fun n => tail n ω) atTop (𝓝 a))
    {W : Set X} (hW : IsOpen W) (ha : a ∈ W) :
    Tendsto (fun n => law ((tail n) ⁻¹' W)ᶜ) atTop (𝓝 0) := by
  let good (n : ℕ) : Set Ω := {ω | ∀ k ≥ n, tail k ω ∈ W}
  let bad (n : ℕ) : Set Ω := (good n)ᶜ
  have hgood (n : ℕ) : MeasurableSet (good n) := by
    change MeasurableSet {ω | ∀ k, n ≤ k → tail k ω ∈ W}
    rw [show {ω | ∀ k, n ≤ k → tail k ω ∈ W} =
      ⋂ k : {k : ℕ // n ≤ k}, (tail k) ⁻¹' W by ext; simp]
    exact MeasurableSet.iInter fun k => hmap k hW.measurableSet
  have hanti : Antitone bad := fun _ _ hnm =>
    Set.compl_subset_compl.mpr (fun _ hx k hk => hx k (hnm.trans hk))
  have hnull : law (⋂ n, bad n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hconv] with ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω.eventually (hW.mem_nhds ha))
    intro hbad
    exact (Set.mem_iInter.mp hbad n) hn
  have hlim : Tendsto (fun n => law (bad n)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop (μ := law) (s := bad)
      (fun n => (hgood n).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => measure_mono
      (Set.compl_subset_compl.mpr (fun _ hω => hω n le_rfl))

/-- Shrinking a retained block by a common scalar sends its failure
probability in every open zero-neighborhood to zero. -/
theorem tendsto_scaledBlockFailure {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommMonoid X] [Module ℝ X] [ContinuousSMul ℝ X]
    (law : Measure Ω) [IsProbabilityMeasure law] (block : Ω → X)
    (hblock : Measurable block) (scale : ℕ → ℝ)
    (hscale : Tendsto scale atTop (𝓝 0)) {W : Set X} (hW : IsOpen W) (h0 : 0 ∈ W) :
    Tendsto (fun n => law ((fun ω => scale n • block ω) ⁻¹' W)ᶜ) atTop (𝓝 0) := by
  apply tendsto_tailFailure law (fun n ω => scale n • block ω) _ _ hW h0
  · intro n
    exact ((continuous_const.smul continuous_id).measurable).comp hblock
  · exact Eventually.of_forall fun ω => by
      simpa only [zero_smul] using hscale.smul (tendsto_const_nhds (x := block ω))

end Measureman

#print axioms Measureman.gaussianCoordinateChange
#print axioms Measureman.gaussianBlockChange
#print axioms Measureman.compactSegmentFailureBound
#print axioms Measureman.tendsto_measure_of_compactSegment
#print axioms Measureman.tendsto_measure_radialAnnuli
#print axioms Measureman.tendsto_gaussian_radialAnnuli
#print axioms Measureman.exists_compactSegmentPerturbation
#print axioms Measureman.isCompact_signedAmplitude
#print axioms Measureman.measurableSet_jointRegularity
#print axioms Measureman.tendsto_tailFailure
#print axioms Measureman.tendsto_scaledBlockFailure
