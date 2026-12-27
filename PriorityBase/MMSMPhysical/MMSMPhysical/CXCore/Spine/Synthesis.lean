import MMSMPhysical.CXCore.Spine.Gaussian
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# P01. Deterministic synthesis on the native smooth topologies

The seminorm tail argument and the rapid diagonal construction adapt
`Spine.Bridges.O5_GaussianRealisation` at revision
`6c42b6d2f19442d30f5ec75e2d510b6d064e3fb1`. Every sum uses the original
physical topology. A prescribed cell can retain its original countable
index, normalized modes and sample map up to almost-everywhere equality.
The rapid construction is for cells with a free choice of law.
-/

noncomputable section
open Filter MeasureTheory BTierLeanTreeMirror
open AttackOnStokes.Bridges
open scoped Topology ENNReal
set_option autoImplicit false

namespace MMSMPhysical.CXCore

/-- Completeness refers to the translation invariant uniformity for the
specified data topology. A complete metric with unrelated uniformity
would not justify the Cauchy criterion used below. -/
structure Geometry (i : MMSM.Case) where
  p : ℕ → Seminorm ℝ (Data i)
  generates : WithSeminorms p
  second : SecondCountableTopology (Data i)
  complete :
    letI : IsTopologicalAddGroup (Data i) := generates.topologicalAddGroup
    @CompleteSpace (Data i) (IsTopologicalAddGroup.rightUniformSpace (Data i))

private theorem summable_of_seminorms {E ι : Type} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (f : ι → E) (hf : ∀ n : ℕ, Summable (fun j => p n (f j))) : Summable f := by
  classical
  rw [summable_iff_vanishing]
  intro U hU
  obtain ⟨I, ε, hε, hsub⟩ := (hp.mem_nhds_iff (0 : E) U).mp hU
  have htail (n : ℕ) : ∃ J : Finset ι, ∀ K : Finset ι, Disjoint K J →
      ∑ j ∈ K, p n (f j) ∈ Metric.ball (0 : ℝ) ε :=
    (summable_iff_vanishing.mp (hf n)) _ (Metric.ball_mem_nhds _ hε)
  choose J hJ using htail
  refine ⟨I.biUnion J, ?_⟩
  intro K hdis
  apply hsub
  rw [Seminorm.mem_ball_zero]
  apply Seminorm.finset_sup_apply_lt hε
  intro n hn
  have hd : Disjoint K (J n) := hdis.mono_right (Finset.subset_biUnion_of_mem J hn)
  have hn0 : 0 ≤ ∑ j ∈ K, p n (f j) := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hs : ∑ j ∈ K, p n (f j) < ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hn0] using hJ n K hd
  have hsum (A : Finset ι) : p n (∑ j ∈ A, f j) ≤ ∑ j ∈ A, p n (f j) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (map_add_le_add (p n) _ _).trans (add_le_add le_rfl ih)
  exact (hsum K).trans_lt hs

/-- A fixed list of already scaled vectors. A finite exceptional set may
depend on the seminorm. The envelope is independent of every probe. -/
structure Modes {i : MMSM.Case} (g : Geometry i) where
  Index : Type
  countable : Countable Index
  mode : Index → Data i
  weight : Index → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  summable : Summable weight
  bound : ∀ n, ∀ᶠ j in cofinite, g.p n (mode j) ≤ weight j
  dense : Dense (↑(Submodule.span ℝ (Set.range mode)) : Set (Data i))

namespace Modes

variable {i : MMSM.Case} {g : Geometry i} (M : Modes g)

def synthesize (ω : M.Index → ℝ) : Data i := ∑' j, ω j • M.mode j

theorem measurable : Measurable M.synthesize := by
  letI : Countable M.Index := M.countable
  letI : SecondCountableTopology (Data i) := g.second
  letI : IsTopologicalAddGroup (Data i) := g.generates.topologicalAddGroup
  letI : ContinuousSMul ℝ (Data i) := g.generates.continuousSMul
  letI : UniformSpace (Data i) := IsTopologicalAddGroup.rightUniformSpace (Data i)
  letI : IsUniformAddGroup (Data i) := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace (Data i) := g.complete
  haveI : (𝓝 (0 : Data i)).IsCountablyGenerated := inferInstance
  haveI : (uniformity (Data i)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  haveI : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Data i) := inferInstance
  letI : MeasurableAdd₂ (Data i) := ⟨continuous_add.measurable⟩
  have hm (j : M.Index) : Measurable (fun ω : M.Index → ℝ => ω j • M.mode j) := by
    have hc : Continuous (fun ω : M.Index → ℝ => ω j • M.mode j) :=
      (continuous_apply j).smul continuous_const
    exact hc.measurable
  exact Measurable.tsum hm

theorem converges (ω : M.Index → ℝ) (hw : Summable (fun j => M.weight j * |ω j|)) :
    HasSum (fun j => ω j • M.mode j) (M.synthesize ω) := by
  letI : IsTopologicalAddGroup (Data i) := g.generates.topologicalAddGroup
  letI : UniformSpace (Data i) := IsTopologicalAddGroup.rightUniformSpace (Data i)
  letI : IsUniformAddGroup (Data i) := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace (Data i) := g.complete
  refine (summable_of_seminorms g.p g.generates (fun j => ω j • M.mode j) ?_).hasSum
  intro n
  refine Summable.of_norm_bounded_eventually hw ?_
  filter_upwards [M.bound n] with j hj
  change ‖g.p n (ω j • M.mode j)‖ ≤ M.weight j * |ω j|
  rw [Real.norm_of_nonneg (apply_nonneg (g.p n) (ω j • M.mode j)),
      map_smul_eq_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)

theorem total : ∃ u : ℕ → Data i, DenseRange u ∧
    ∀ n, u n ∈ Submodule.span ℝ (Set.range M.mode) := by
  letI : SecondCountableTopology (Data i) := g.second
  let V := Submodule.span ℝ (Set.range M.mode)
  let S : Set (Data i) := ↑V
  letI : Nonempty S := ⟨⟨0, V.zero_mem⟩⟩
  let u := TopologicalSpace.denseSeq S
  refine ⟨fun n => (u n).val, ?_, fun n => (u n).property⟩
  exact M.dense.denseRange_val.comp (TopologicalSpace.denseRange_denseSeq S)
    continuous_subtype_val

def measure : Measure (Data i) := (noise M.Index).map M.synthesize

theorem measure_eq (X : (M.Index → ℝ) → Data i)
    (hX : ∀ᵐ ω ∂noise M.Index, HasSum (fun j => ω j • M.mode j) (X ω)) :
    M.measure = (noise M.Index).map X := by
  letI : Countable M.Index := M.countable
  letI : T2Space (Data i) := dataT2 i
  unfold measure
  apply Measure.map_congr
  filter_upwards [weighted_coordinates M.weight M.nonneg M.summable, hX] with ω hw hx
  exact (M.converges ω hw).unique hx

end Modes

def sampler {g : ∀ i, Geometry i} (M : ∀ i, Modes (g i)) : Sampler where
  Index i := (M i).Index
  countable i := (M i).countable
  mode i := (M i).mode
  weight i := (M i).weight
  nonneg i := (M i).nonneg
  summable i := (M i).summable
  sample i := (M i).synthesize
  measurable i := (M i).measurable
  converges i := (M i).converges
  total i := (M i).total

theorem sampler_law {g : ∀ i, Geometry i} (M : ∀ i, Modes (g i)) (i : MMSM.Case) :
    law (laws (sampler M)) i = (M i).measure := rfl

namespace Geometry

variable {i : MMSM.Case} (g : Geometry i)

def scale (e : ℕ → Data i) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ)^j / (1 + ∑ n ∈ Finset.range (j + 1), g.p n (e j))

theorem scale_pos (e : ℕ → Data i) (j : ℕ) : 0 < g.scale e j := by
  unfold scale
  have hn : 0 ≤ ∑ n ∈ Finset.range (j + 1), g.p n (e j) :=
    Finset.sum_nonneg (fun _ _ => apply_nonneg _ _)
  exact div_pos (pow_pos (by norm_num) _) (add_pos_of_pos_of_nonneg zero_lt_one hn)

theorem scale_bound (e : ℕ → Data i) {n j : ℕ} (hn : n ≤ j) :
    g.p n (g.scale e j • e j) ≤ (1 / 2 : ℝ)^j := by
  have hsum : g.p n (e j) ≤ ∑ k ∈ Finset.range (j + 1), g.p k (e j) :=
    Finset.single_le_sum (fun k _ => apply_nonneg (g.p k) (e j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hd : 0 < 1 + ∑ k ∈ Finset.range (j + 1), g.p k (e j) :=
    add_pos_of_pos_of_nonneg zero_lt_one ((apply_nonneg (g.p n) (e j)).trans hsum)
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (g.scale_pos e j)]
  unfold scale
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hd).mpr
    (mul_le_mul_of_nonneg_left (hsum.trans (le_add_of_nonneg_left zero_le_one))
      (pow_nonneg (by norm_num) _))

/-- Scaling preserves the dense span while ensuring a geometric tail in
each seminorm after finitely many indices. -/
def fromDense (e : ℕ → Data i) (he : DenseRange e) : Modes g where
  Index := ℕ
  countable := inferInstance
  mode j := g.scale e j • e j
  weight j := (1 / 2 : ℝ)^j
  nonneg j := pow_nonneg (by norm_num) j
  summable := summable_geometric_of_norm_lt_one (by norm_num)
  bound := by
    intro n
    rw [Nat.cofinite_eq_atTop]
    exact eventually_atTop.2 ⟨n, fun _ hj => g.scale_bound e hj⟩
  dense := by
    have hd : Dense (Set.range e) := he
    apply hd.mono
    rintro x ⟨j, rfl⟩
    let V := Submodule.span ℝ (Set.range (fun k => g.scale e k • e k))
    have h : g.scale e j • e j ∈ V := Submodule.subset_span ⟨j, rfl⟩
    have h' := V.smul_mem (g.scale e j)⁻¹ h
    rw [inv_smul_smul₀ (g.scale_pos e j).ne'] at h'
    exact h'

def rapid : Modes g := by
  letI : SecondCountableTopology (Data i) := g.second
  exact g.fromDense (TopologicalSpace.denseSeq (Data i))
    (TopologicalSpace.denseRange_denseSeq (Data i))

end Geometry

def rapidSampler (g : ∀ i, Geometry i) : Sampler :=
  sampler (g := g) (fun i => (g i).rapid)

/-- Retain one designated family of modes, such as the original T³ modes,
and choose the rapid series only in the other cells. -/
def preserveModes (g : ∀ i, Geometry i) (j : MMSM.Case) (M : Modes (g j)) :
    ∀ i, Modes (g i) := by
  classical
  exact Function.update (fun i => (g i).rapid) j M

def preserveSampler (g : ∀ i, Geometry i) (j : MMSM.Case) (M : Modes (g j)) : Sampler :=
  sampler (g := g) (preserveModes g j M)

theorem preserve_law (g : ∀ i, Geometry i) (j : MMSM.Case) (M : Modes (g j))
    (X : (M.Index → ℝ) → Data j)
    (hX : ∀ᵐ ω ∂noise M.Index, HasSum (fun k => ω k • M.mode k) (X ω)) :
    law (laws (preserveSampler g j M)) j = (noise M.Index).map X := by
  classical
  have h : preserveModes g j M j = M := by simp [preserveModes]
  change (preserveModes g j M j).measure = _
  rw [h]
  exact M.measure_eq X hX

section NativeTopology

/- The compactified-jet proof here follows MeasuremanSchwartzTopology
in the DeterministicSupply sources of the same revision. -/
open Topology
open scoped SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def compactWeightedJet (k n : ℕ) (f : 𝓢(V,V)) :
    C(OnePoint V, V [×n]→L[ℝ] V) := by
  let g (x : V) := ‖x‖^k • iteratedFDeriv ℝ n f x
  have hcD : Continuous (iteratedFDeriv ℝ n f) := (f.smooth n).continuous_iteratedFDeriv (by norm_cast)
  have hc : Continuous g := (continuous_norm.pow k).smul hcD
  refine OnePoint.continuousMapMk (⟨g, hc⟩ : C(V, V [×n]→L[ℝ] V)) 0 ?_
  rw [coclosedCompact_eq_cocompact]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let P := SchwartzMap.seminorm ℝ (k+1) n f
  filter_upwards [(tendsto_norm_cocompact_atTop (E := V)).eventually_gt_atTop (max 1 (P/ε))] with x hx
  change dist (‖x‖^k • iteratedFDeriv ℝ n f x) 0 < ε
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpos : 0 < ‖x‖ := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hx)
  have hεx := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hx)
  apply lt_of_mul_lt_mul_left (a := ‖x‖) _ hpos.le
  have h := f.le_seminorm ℝ (k+1) n x
  rw [pow_succ] at h
  dsimp [P] at hεx
  nlinarith only [h, hεx]

private theorem dist_compactWeightedJet (k n : ℕ) (f g : 𝓢(V,V)) :
    dist (compactWeightedJet k n f) (compactWeightedJet k n g) =
      SchwartzMap.seminorm ℝ k n (f-g) := by
  have he (x : V) :
      dist (compactWeightedJet k n f (x : OnePoint V)) (compactWeightedJet k n g (x : OnePoint V)) =
        ‖x‖^k * ‖iteratedFDeriv ℝ n (f-g : 𝓢(V,V)) x‖ := by
    change dist (‖x‖^k • iteratedFDeriv ℝ n f x) (‖x‖^k • iteratedFDeriv ℝ n g x) = _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    congr 2
    exact (iteratedFDeriv_sub_apply (f.contDiffAt n) (g.contDiffAt n)).symm
  apply le_antisymm
  · apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro x
    induction x using OnePoint.rec with
    | infty =>
      change dist 0 (0 : V [×n]→L[ℝ] V) ≤ _
      simpa only [dist_self] using (apply_nonneg (SchwartzMap.seminorm ℝ k n) (f-g))
    | coe x =>
      rw [he]
      exact (f-g).le_seminorm ℝ k n x
  · apply SchwartzMap.seminorm_le_bound _ _ _ _ dist_nonneg
    intro x
    rw [← he]
    exact ContinuousMap.dist_apply_le_dist _

/-- Countably many compactified weighted derivatives induce the Schwartz
topology. Each target is a second-countable space of continuous functions. -/
private theorem schwartz_secondCountable : SecondCountableTopology 𝓢(V,V) := by
  let J (f : 𝓢(V,V)) (i : ℕ × ℕ) := compactWeightedJet i.1 i.2 f
  letI : SecondCountableTopology (OnePoint V) :=
    (onePointEquivSphereOfFinrankEq (V := V) (ι := Fin (Module.finrank ℝ V + 1))
      (by simp)).isInducing.secondCountableTopology
  letI (n : ℕ) : FiniteDimensional ℝ (V [×n]→L[ℝ] V) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  have hind : Topology.IsInducing J := by
    apply isInducing_iff_nhds.mpr
    intro f
    let L := Filter.comap J (𝓝 (J f))
    have hj : Tendsto J L (𝓝 (J f)) := tendsto_comap
    have hc : Continuous J := by
      apply continuous_pi
      intro i
      apply continuous_iff_continuousAt.mpr
      intro g
      apply (Metric.tendsto_nhds (u := fun a => J a i)).mpr
      intro ε hε
      have hh := ((schwartz_withSeminorms ℝ V V).tendsto_nhds id g).mp tendsto_id i ε hε
      simpa only [J, dist_compactWeightedJet, schwartzSeminormFamily, id_eq] using hh
    refine le_antisymm (hc.tendsto f).le_comap ?_
    change Tendsto id L (𝓝 f)
    apply ((schwartz_withSeminorms ℝ V V).tendsto_nhds id f).mpr
    intro i ε hε
    have hh := (Metric.tendsto_nhds (u := fun a => J a i)).mp (tendsto_pi_nhds.mp hj i) ε hε
    simpa only [J, dist_compactWeightedJet, schwartzSeminormFamily, id_eq] using hh
  exact hind.secondCountableTopology

private theorem periodicSecond (d : ℕ) :
    letI : TopologicalSpace (TorusCore d) := D2_TORUS.physicalTopology d
    SecondCountableTopology (TorusCore d) := by
  letI : TopologicalSpace (TorusCore d) := D2_TORUS.physicalTopology d
  letI : SecondCountableTopology UnitAddCircle :=
    QuotientAddGroup.instSecondCountableTopology (AddSubgroup.zmultiples (1 : ℝ))
  letI : SecondCountableTopology (D2_TORUS.Torus d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → UnitAddCircle))
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI : CompactSpace UnitAddCircle := AddCircle.compactSpace 1
  letI : SecondCountableTopology C(D2_TORUS.Torus d, ℂ) :=
    ContinuousMap.instSecondCountableTopology (X := D2_TORUS.Torus d) (Y := ℂ)
  let J := fun v : TorusCore d => fun w j => D2_TORUS.jetMap v w j
  have h : Topology.IsInducing J := ⟨rfl⟩
  exact h.secondCountableTopology

theorem dataSecond (i : MMSM.Case) : SecondCountableTopology (Data i) := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact periodicSecond d.val
  | wholeSpace =>
    let E := ModifiedNSE.Euclidean.Space d.val
    letI : SecondCountableTopology 𝓢(E,E) := schwartz_secondCountable
    exact TopologicalSpace.secondCountableTopology_induced (WholeCore d.val) 𝓢(E,E)
      (DomainFrechetIsomorphism.solenoidalSchwartz d.val).subtype

private theorem enumerateSeminorms {E ι : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Countable ι] [Nonempty ι]
    {p : ι → Seminorm ℝ E} (hp : WithSeminorms p) :
    ∃ q : ℕ → Seminorm ℝ E, WithSeminorms q := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp
    (Set.countable_univ : (Set.univ : Set ι).Countable)
  refine ⟨p ∘ e, hp.congr ?_ ?_⟩
  · intro j
    refine ⟨{e j}, 1, ?_⟩
    simp
  · intro k
    obtain ⟨j, rfl⟩ := he (Set.mem_univ k)
    refine ⟨{j}, 1, ?_⟩
    simp

private theorem piSeminorms (ι : Type) [Countable ι] [Nonempty ι]
    {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (h : ∃ q : ℕ → Seminorm ℝ E, WithSeminorms q) :
    ∃ q : ℕ → Seminorm ℝ (ι → E), WithSeminorms q := by
  obtain ⟨q, hq⟩ := h
  exact enumerateSeminorms (withSeminorms_pi (κ := fun _ : ι => ℕ)
    (E := fun _ : ι => E) (p := fun _ => q) (fun _ => hq))

open D2_TORUS in
private def momentLinear {d : ℕ} (P : Primes d) :
    constrainedSpace P →ₗ[ℝ] (ℕ → Fin d → lp (fun _ : P.Index => ℂ) 1) where
  toFun := momentLevel P
  map_add' := by
    intro b c
    funext m j
    ext k
    change (Primes.weight m (P.valuation k)) • (b.val k j + c.val k j) =
      (Primes.weight m (P.valuation k)) • b.val k j +
        (Primes.weight m (P.valuation k)) • c.val k j
    rw [smul_add]
  map_smul' := by
    intro r b
    funext m j
    ext k
    change (Primes.weight m (P.valuation k)) • (r • b.val k j) =
      r • (Primes.weight m (P.valuation k) • b.val k j)
    exact smul_comm _ _ _

open D2_TORUS in
private theorem periodicSeminorms (d : ℕ) (hd : 2 ≤ d) :
    letI : TopologicalSpace (TorusCore d) := physicalTopology d
    ∃ p : ℕ → Seminorm ℝ (TorusCore d), WithSeminorms p := by
  letI : TopologicalSpace (TorusCore d) := physicalTopology d
  let P := DomainFrechetIsomorphism.coordinatePrimes d
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  letI : Nonempty (Fin d) := ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩⟩
  let B := lp (fun _ : P.Index => ℂ) 1
  obtain ⟨p, hp⟩ := piSeminorms ℕ (piSeminorms (Fin d)
    (enumerateSeminorms (norm_withSeminorms ℝ B)))
  let F := (momentLinear P).comp (fourierLinearEquiv P).toLinearMap
  have hM : Topology.IsInducing (momentLinear P) := ⟨rfl⟩
  have hF : Topology.IsInducing F :=
    hM.comp (fourierFrechetEquiv P).toHomeomorph.isInducing
  exact ⟨_, Topology.IsInducing.withSeminorms (f := F) hp hF⟩

private theorem wholeSeminorms (d : ℕ) :
    ∃ p : ℕ → Seminorm ℝ (WholeCore d), WithSeminorms p := by
  let E := ModifiedNSE.Euclidean.Space d
  obtain ⟨p, hp⟩ := enumerateSeminorms (schwartz_withSeminorms ℝ E E)
  let F := (DomainFrechetIsomorphism.solenoidalSchwartz d).subtype
  have hF : Topology.IsInducing F := ⟨rfl⟩
  exact ⟨_, Topology.IsInducing.withSeminorms (f := F) hp hF⟩

/-- The native periodic seminorms are obtained through the existing
Fourier homeomorphism. The whole-space seminorms restrict the actual
Schwartz seminorms to the solenoidal kernel. -/
theorem dataSeminorms (i : MMSM.Case) :
    ∃ p : ℕ → Seminorm ℝ (Data i), WithSeminorms p := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact periodicSeminorms d.val d.property
  | wholeSpace => exact wholeSeminorms d.val

def DataComplete (i : MMSM.Case) : Prop :=
  ∀ h : IsTopologicalAddGroup (Data i),
    letI : IsTopologicalAddGroup (Data i) := h
    @CompleteSpace (Data i) (IsTopologicalAddGroup.rightUniformSpace (Data i))

section PeriodicCompleteness

open D2_TORUS

variable {d : ℕ} (P : Primes d)

private abbrev Tower := ℕ → Fin d → lp (fun _ : P.Index => ℂ) 1

/-- In the ambient product the level-zero coefficients determine every other
level. The remaining three equations encode mean, reality and divergence. -/
private theorem tower_range :
    Set.range (momentLinear P) =
      {u : Tower P |
        (∀ m j k, u m j k = Primes.weight m (P.valuation k) • u 0 j k) ∧
        (∀ j, u 0 j 1 = 0) ∧
        (∀ k j, u 0 j (k⁻¹) = star (u 0 j k)) ∧
        ∀ k, ∑ j, (P.valuation k j : ℂ) * u 0 j k = 0} := by
  have zeroLevel (b : constrainedSpace P) (j : Fin d) (k : P.Index) :
      momentLinear P b 0 j k = b.val k j := by
    change Primes.weight 0 (P.valuation k) • b.val k j = _
    simp [Primes.weight]
  ext u
  constructor
  · rintro ⟨b, rfl⟩
    have hb := (mem_constrainedSpace P).mp b.property
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m j k
      rw [zeroLevel]
      rfl
    · intro j
      rw [zeroLevel]
      exact hb.2.1 j
    · intro k j
      rw [zeroLevel, zeroLevel]
      exact hb.2.2.1 k j
    · intro k
      simp only [zeroLevel]
      exact hb.2.2.2 k
  · rintro ⟨hc, hz, hr, hd⟩
    let b : P.Arithmetic := fun k j => u 0 j k
    have hb : b ∈ constrainedSpace P := by
      refine (mem_constrainedSpace P).mpr ⟨?_, hz, hr, hd⟩
      intro m j
      have hs : Summable (fun k => ‖u m j k‖) := by
        simpa using (lp.memℓp (u m j)).summable (by simp)
      refine hs.congr fun k => ?_
      have hw : 0 ≤ Primes.weight m (P.valuation k) := by
        unfold Primes.weight
        positivity
      change ‖u m j k‖ = Primes.weight m (P.valuation k) * ‖u 0 j k‖
      rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    refine ⟨⟨b, hb⟩, ?_⟩
    funext m j
    ext k
    exact (hc m j k).symm

private theorem tower_closed : IsClosed (Set.range (momentLinear P)) := by
  have ev (m : ℕ) (j : Fin d) (k : P.Index) : Continuous (fun u : Tower P => u m j k) :=
    (lp.evalCLM ℂ (fun _ : P.Index => ℂ) 1 k).continuous.comp
      ((continuous_apply j).comp (continuous_apply m))
  rw [tower_range]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun m => isClosed_iInter fun j => isClosed_iInter fun k => ?_
    have hw : Continuous (fun _ : Tower P => Primes.weight m (P.valuation k)) :=
      continuous_const
    exact isClosed_eq (ev m j k) (hw.smul (ev 0 j k))
  · exact isClosed_iInter fun j => isClosed_eq (ev 0 j 1) continuous_const
  · exact isClosed_iInter fun k => isClosed_iInter fun j =>
      isClosed_eq (ev 0 j k⁻¹) (ev 0 j k).star
  · refine isClosed_iInter fun k => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (ev 0 j k))

private theorem periodicComplete (n : ℕ) :
    letI : TopologicalSpace (TorusCore n) := physicalTopology n
    ∀ h : IsTopologicalAddGroup (TorusCore n),
      letI : IsTopologicalAddGroup (TorusCore n) := h
      @CompleteSpace (TorusCore n) (IsTopologicalAddGroup.rightUniformSpace (TorusCore n)) := by
  letI : TopologicalSpace (TorusCore n) := physicalTopology n
  intro h
  letI : IsTopologicalAddGroup (TorusCore n) := h
  letI : UniformSpace (TorusCore n) := IsTopologicalAddGroup.rightUniformSpace (TorusCore n)
  letI : IsUniformAddGroup (TorusCore n) := isUniformAddGroup_of_addCommGroup
  let Q := DomainFrechetIsomorphism.coordinatePrimes n
  letI : TopologicalSpace (constrainedSpace Q) := primeTopology Q
  let F := (momentLinear Q).comp (fourierLinearEquiv Q).toLinearMap
  have hM : Topology.IsInducing (momentLinear Q) := ⟨rfl⟩
  have hF : Topology.IsInducing F :=
    hM.comp (fourierFrechetEquiv Q).toHomeomorph.isInducing
  have hU : IsUniformInducing F := AddMonoidHom.isUniformInducing_of_isInducing (f := F) hF
  have hR : Set.range F = Set.range (momentLinear Q) := by
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fourierLinearEquiv Q a, rfl⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := (fourierLinearEquiv Q).surjective b
      exact ⟨a, rfl⟩
  apply (completeSpace_iff_isComplete_range hU).mpr
  rw [hR]
  exact (tower_closed Q).isComplete

theorem torusComplete (n : {n : ℕ // 2 ≤ n}) : DataComplete (n, .torus) :=
  periodicComplete n.val

end PeriodicCompleteness

section SchwartzCompleteness

/- The absolute series calculation is adapted from MeasuremanGaussianSeries
at the same revision. The controlled-sequence argument upgrades it to
completeness independently of the choice of sampled modes. -/
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Absolute summability in the Schwartz seminorms gives a Schwartz function
whose values are the pointwise sums, with explicit bounds on every seminorm. -/
private theorem exists_schwartz_sum (f : ℕ → 𝓢(E,F))
    (hf : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (f j)) :
    ∃ S : 𝓢(E,F), (∀ x, S x = ∑' j, f j x) ∧
      ∀ k n, SchwartzMap.seminorm ℝ k n S ≤ ∑' j, SchwartzMap.seminorm ℝ k n (f j) := by
  let v (n j : ℕ) := SchwartzMap.seminorm ℝ 0 n (f j)
  have hv (n : ℕ) (_ : (n : ℕ∞) ≤ ⊤) : Summable (v n) := hf 0 n
  have hd (n j : ℕ) (x : E) (_ : (n : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ n (f j) x‖ ≤ v n j := (f j).norm_iteratedFDeriv_le_seminorm ℝ n x
  have hs (j : ℕ) := (f j).smooth ⊤
  have hb (k n : ℕ) (x : E) :
      ‖x‖^k * ‖iteratedFDeriv ℝ n (fun y => ∑' j, f j y) x‖ ≤
        ∑' j, SchwartzMap.seminorm ℝ k n (f j) := by
    let D (j : ℕ) := iteratedFDeriv ℝ n (f j) x
    have hD : Summable fun j => ‖D j‖ := Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => hd n j x le_top) (hf 0 n)
    rw [iteratedFDeriv_tsum_apply (f := fun j x => f j x) (v := v) (k := n) hs hv hd le_top x]
    change ‖x‖^k * ‖∑' j, D j‖ ≤ _
    calc
      _ ≤ ‖x‖^k * ∑' j, ‖D j‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hD) (by positivity)
      _ = ∑' j, ‖x‖^k * ‖D j‖ := (tsum_mul_left).symm
      _ ≤ _ := (hD.mul_left _).tsum_le_tsum (fun j => (f j).le_seminorm ℝ k n x) (hf k n)
  let S : 𝓢(E,F) := ⟨fun y => ∑' j, f j y, contDiff_tsum (f := fun j x => f j x) (v := v) hs hv hd,
    fun k n => ⟨_, hb k n⟩⟩
  exact ⟨S, fun _ => rfl, fun k n => S.seminorm_le_bound ℝ k n
    (tsum_nonneg fun _ => apply_nonneg _ _) (hb k n)⟩

/-- The convergence is in the full Schwartz topology. -/
private theorem exists_schwartz_partial_sum_limit (f : ℕ → 𝓢(E,F))
    (hf : ∀ k n, Summable fun j => SchwartzMap.seminorm ℝ k n (f j)) :
    ∃ S : 𝓢(E,F), Tendsto (fun m => ∑ j ∈ Finset.range m, f j) atTop (𝓝 S) := by
  obtain ⟨S, hS, _⟩ := exists_schwartz_sum f hf
  refine ⟨S, ((schwartz_withSeminorms ℝ E F).tendsto_nhds _ _).mpr ?_⟩
  rintro ⟨k,n⟩ ε hε
  have ht := tendsto_sum_nat_add (fun j => SchwartzMap.seminorm ℝ k n (f j))
  filter_upwards [ht.eventually_lt_const hε] with m hm
  obtain ⟨T, hT, hb⟩ := exists_schwartz_sum (fun j => f (j+m))
    (fun a b => (summable_nat_add_iff m).mpr (hf a b))
  have he : (∑ j ∈ Finset.range m, f j) + T = S := by
    ext x
    rw [add_apply, sum_apply, hS, hT]
    exact (Summable.of_norm_bounded (hf 0 0) (fun j => (f j).norm_le_seminorm ℝ x)).sum_add_tsum_nat_add m
  change SchwartzMap.seminorm ℝ k n ((∑ j ∈ Finset.range m, f j) - S) < ε
  rw [← he, sub_add_cancel_left, map_neg_eq_map]
  exact (hb k n).trans_lt hm

/-- At step j, control the first (j+1)² weighted derivatives by 2⁻ʲ.
Every difference series then converges in every Schwartz seminorm. -/
private theorem completeSchwartz : CompleteSpace 𝓢(E,F) := by
  haveI : (𝓝 (0 : 𝓢(E,F))).IsCountablyGenerated := inferInstance
  haveI : (uniformity 𝓢(E,F)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let p := schwartzSeminormFamily ℝ E F
  let I (j : ℕ) := Finset.range (j+1) ×ˢ Finset.range (j+1)
  let B (j : ℕ) := ((I j).sup p).ball 0 ((1 / 2 : ℝ)^j)
  let U (j : ℕ) := (fun z : 𝓢(E,F) × 𝓢(E,F) => z.2 - z.1) ⁻¹' B j
  have hU (j : ℕ) : U j ∈ uniformity 𝓢(E,F) := by
    have hB : B j ∈ 𝓝 (0 : 𝓢(E,F)) :=
      ((schwartz_withSeminorms ℝ E F).mem_nhds_iff _ _).mpr
        ⟨I j, (1 / 2 : ℝ)^j, pow_pos (by norm_num) _, Set.Subset.rfl⟩
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.preimage_mem_comap hB
  refine UniformSpace.complete_of_convergent_controlled_sequences U hU ?_
  intro u hu
  let f (j : ℕ) := u (j+1) - u j
  have hf (k n : ℕ) : Summable (fun j => SchwartzMap.seminorm ℝ k n (f j)) := by
    have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ)^j) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop n] with j hk hn
    have hm : (k,n) ∈ I j := Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩
    have ht : f j ∈ ((I j).sup p).ball 0 ((1 / 2 : ℝ)^j) :=
      hu j j (j+1) le_rfl (Nat.le_succ j)
    have hs : p (k,n) ≤ (I j).sup p := Finset.le_sup hm
    change ‖p (k,n) (f j)‖ ≤ (1 / 2 : ℝ)^j
    rw [Real.norm_of_nonneg (apply_nonneg (p (k,n)) (f j))]
    rw [Seminorm.mem_ball_zero] at ht
    exact (Seminorm.le_def.mp hs (f j)).trans ht.le
  obtain ⟨S, hS⟩ := exists_schwartz_partial_sum_limit f hf
  refine ⟨S + u 0, ?_⟩
  have ht : Tendsto (fun n => (∑ j ∈ Finset.range n, f j) + u 0) atTop (𝓝 (S + u 0)) :=
    hS.add_const _
  simpa only [f, Finset.sum_range_sub, sub_add_cancel] using ht

private theorem wholeCoreComplete (d : ℕ) : CompleteSpace (WholeCore d) := by
  let X := ModifiedNSE.Euclidean.Space d
  letI : CompleteSpace 𝓢(X,X) := completeSchwartz
  exact (DomainFrechetIsomorphism.isClosed_solenoidalSchwartz d).isComplete.completeSpace_coe

theorem wholeComplete (n : {n : ℕ // 2 ≤ n}) : DataComplete (n, .wholeSpace) := by
  intro h
  let X := ModifiedNSE.Euclidean.Space n.val
  let F : WholeCore n.val →ₗ[ℝ] 𝓢(X,X) :=
    (DomainFrechetIsomorphism.solenoidalSchwartz n.val).subtype
  have hF : IsUniformInducing F := ⟨rfl⟩
  letI : IsUniformAddGroup (WholeCore n.val) :=
    IsUniformInducing.isUniformAddGroup F hF
  change @CompleteSpace (WholeCore n.val)
    (IsTopologicalAddGroup.rightUniformSpace (WholeCore n.val))
  rw [IsUniformAddGroup.rightUniformSpace_eq (G := WholeCore n.val) (u := inferInstance)]
  exact wholeCoreComplete n.val

end SchwartzCompleteness

theorem dataComplete (i : MMSM.Case) : DataComplete i := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact torusComplete d
  | wholeSpace => exact wholeComplete d

def nativeGeometry (hc : ∀ i, DataComplete i) (i : MMSM.Case) : Geometry i where
  p := (dataSeminorms i).choose
  generates := (dataSeminorms i).choose_spec
  second := dataSecond i
  complete := hc i (dataSeminorms i).choose_spec.topologicalAddGroup

def nativeRapidSampler (hc : ∀ i, DataComplete i) : Sampler :=
  rapidSampler (nativeGeometry hc)

/-- A fixed full-support Gaussian candidate on every native space with
free law choice. Use the next construction for a designated T³ sampler. -/
def freeSampler : Sampler := nativeRapidSampler dataComplete

def threeTorus : MMSM.Case := (⟨3, by decide⟩, .torus)

def withThreeTorus (M : Modes (nativeGeometry dataComplete threeTorus)) : Sampler :=
  preserveSampler (nativeGeometry dataComplete) threeTorus M

theorem withThreeTorus_law (M : Modes (nativeGeometry dataComplete threeTorus))
    (X : (M.Index → ℝ) → Data threeTorus)
    (hX : ∀ᵐ ω ∂noise M.Index, HasSum (fun k => ω k • M.mode k) (X ω)) :
    law (laws (withThreeTorus M)) threeTorus = (noise M.Index).map X :=
  preserve_law (nativeGeometry dataComplete) threeTorus M X hX

end NativeTopology

end MMSMPhysical.CXCore
end
