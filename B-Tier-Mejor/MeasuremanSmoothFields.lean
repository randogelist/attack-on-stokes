import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Filter Set Topology
open scoped Topology ContDiff

namespace Measureman

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem compact_segment (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (by apply AffineMap.lineMap_continuous)

private theorem closed_forall {X : Type*} {ι : Sort*} [TopologicalSpace X] {P : ι → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  simpa only [ofPred_forall] using isClosed_iInter h

/-- A continuous derivative on a convex domain is characterized by closed
two-point estimates. A maximizing intermediate point belongs to a compact segment. -/
private theorem derivative_iff_segment_bounds {D : Set E} (hD : Convex ℝ D)
    (f : C(E,F)) (L : C(E,E →L[ℝ] F)) :
    (∀ x ∈ D, HasFDerivWithinAt f (L x) D x) ↔
      ∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ segment ℝ x y,
        ‖f y - f x - L x (y-x)‖ ≤ ‖L z-L x‖ * ‖y-x‖ := by
  constructor
  · intro hd x hx y hy
    have hc : Continuous (fun z => ‖L z-L x‖) := (L.continuous.sub continuous_const).norm
    obtain ⟨z,hz,hmax⟩ := (compact_segment x y).exists_isMaxOn
      ⟨x, left_mem_segment ℝ x y⟩ hc.continuousOn
    refine ⟨z,hz,Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (fun a ha =>
      (hd a (hD.segment_subset hx hy ha)).mono (hD.segment_subset hx hy)) (fun a ha => hmax ha)
      (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)⟩
  · intro hb x hx
    apply HasFDerivWithinAt.of_isLittleO
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp L.continuous.continuousAt ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hy hxy
    obtain ⟨z,hz,hbound⟩ := hb x hx y hy
    have hzδ : dist z x < δ := (segment_subset_closedBall_left x y hz).trans_lt
      (by simpa [dist_comm] using hxy : dist x y < δ)
    exact hbound.trans (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hd hzδ).le) (norm_nonneg _))

/-- The derivative constraint is closed in the topology of locally uniform
convergence of both the field and the candidate derivative. -/
theorem isClosed_derivative_constraint [LocallyCompactSpace E] {D : Set E} (hD : Convex ℝ D) :
    IsClosed {p : C(E,F) × C(E,E →L[ℝ] F) | ∀ x ∈ D, HasFDerivWithinAt p.1 (p.2 x) D x} := by
  simp_rw [derivative_iff_segment_bounds hD]
  apply closed_forall
  intro x
  apply closed_forall
  intro hx
  apply closed_forall
  intro y
  apply closed_forall
  intro hy
  let K := segment ℝ x y
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (compact_segment x y)
  let A := C(E,F) × C(E,E →L[ℝ] F)
  let T : Set (A × K) := {w | ‖w.1.1 y - w.1.1 x - w.1.2 x (y-x)‖ ≤
    ‖w.1.2 w.2.val - w.1.2 x‖ * ‖y-x‖}
  have hclosed : IsClosed T := by
    dsimp [T,A,K]
    apply isClosed_le <;> fun_prop
  convert (isClosedMap_fst_of_compactSpace T hclosed) using 1
  ext p
  constructor
  · rintro ⟨z,hz,hh⟩; exact ⟨(p,⟨z,hz⟩),hh,rfl⟩
  · rintro ⟨⟨_,⟨z,hz⟩⟩,hh,rfl⟩; exact ⟨z,hz,hh⟩

/-- The field and a continuous multilinear field for every derivative order,
all in the topology of uniform convergence on compact sets. -/
abbrev SmoothFieldCode (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  C(E,F) × ((n : ℕ) → C(E, E [×n]→L[ℝ] F))

def smoothFieldCodes (D : Set E) : Set (SmoothFieldCode E F) :=
  {p | HasFTaylorSeriesUpToOn (⊤ : ℕ∞) p.1 (fun x n => p.2 n x) D}

theorem isClosed_smoothFieldCodes [LocallyCompactSpace E] {D : Set E} (hD : Convex ℝ D) :
    IsClosed (smoothFieldCodes D : Set (SmoothFieldCode E F)) := by
  let Z : Set (SmoothFieldCode E F) := {p | ∀ x ∈ D, (p.2 0 x).curry0 = p.1 x}
  let H (n : ℕ) : Set (SmoothFieldCode E F) := {p | ∀ x ∈ D,
    HasFDerivWithinAt (p.2 n) (p.2 (n+1) x).curryLeft D x}
  have he : smoothFieldCodes D = Z ∩ ⋂ n, H n := by
    ext p
    constructor
    · intro h
      exact ⟨h.zero_eq, mem_iInter.mpr fun n => h.fderivWithin n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))⟩
    · rintro ⟨hz,hh⟩
      exact ⟨hz, fun n _ => mem_iInter.mp hh n, fun n _ => (p.2 n).continuous.continuousOn⟩
  rw [he]
  apply IsClosed.inter
  · apply closed_forall
    intro x
    apply closed_forall
    intro _
    apply isClosed_eq _ (by fun_prop)
    exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp
      ((continuous_eval_const x).comp ((continuous_apply 0).comp continuous_snd))
  · apply isClosed_iInter
    intro n
    let T := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
    let G (p : SmoothFieldCode E F) := (p.2 n, (⟨T,T.continuous⟩ : C(_, _)).comp (p.2 (n+1)))
    apply (isClosed_derivative_constraint (F := E [×n]→L[ℝ] F) hD).preimage (f := G)
    exact ((continuous_apply n).comp continuous_snd).prodMk
      (ContinuousMap.continuous_postcomp _ |>.comp ((continuous_apply (n+1)).comp continuous_snd))

/-- A continuous retraction gives an ambient continuous code for each field
smooth up to the boundary. The code only imposes derivative identities in D. -/
theorem exists_smoothFieldCode {D : Set E} (hD : UniqueDiffOn ℝ D)
    (r : C(E,E)) (hr : ∀ x, r x ∈ D) (hid : ∀ x ∈ D, r x = x)
    {f : E → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) :
    ∃ p : SmoothFieldCode E F, p ∈ smoothFieldCodes D ∧ EqOn p.1 f D := by
  let P := ftaylorSeriesWithin ℝ f D
  have ht := hf.ftaylorSeriesWithin hD
  let u : C(E,F) := ⟨f ∘ r, hf.continuousOn.comp_continuous r.continuous hr⟩
  let J (n : ℕ) : C(E,E [×n]→L[ℝ] F) := ⟨fun x => P (r x) n,
    (ht.cont n (WithTop.coe_le_coe.mpr le_top)).comp_continuous r.continuous hr⟩
  have he : EqOn u f D := fun x hx => congrArg f (hid x hx)
  refine ⟨(u,J), ?_,he⟩
  exact (ht.congr he).congr_series (fun n _ x hx => by change P x n = P (r x) n; rw [hid x hx])

/-- Uniform error on each compact set controls all compact-open neighborhoods. -/
theorem tendsto_field_of_compact_bounds {X V ι : Type*} [TopologicalSpace X] [PseudoMetricSpace V]
    {l : Filter ι} {F : ι → C(X,V)} {f : C(X,V)}
    (h : ∀ K : Set X, IsCompact K → ∀ δ > (0 : ℝ),
      ∀ᶠ i in l, ∀ x ∈ K, dist (f x) (F i x) < δ) : Tendsto F l (𝓝 f) := by
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK U hU hmaps
  obtain ⟨δ, hδ, hsub⟩ := (hK.image f.continuous).exists_thickening_subset_open hU
    hmaps.image_subset
  filter_upwards [h K hK δ hδ] with i hi x hx
  exact hsub (Metric.mem_thickening_iff.mpr
    ⟨f x, Set.mem_image_of_mem f hx, (dist_comm _ _).trans_lt (hi x hx)⟩)

/-- The bad pairs (nearby field, point) project to a closed set because the
points lie in a compact set. Its complement gives a uniform error neighborhood. -/
private theorem eventually_close_on_compact {X V : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [PseudoMetricSpace V] (f : C(X,V)) {K : Set X}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g in 𝓝 f, ∀ x ∈ K, dist (f x) (g x) < δ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let bad : Set (C(X,V) × K) := {q | δ ≤ dist (f q.2) (q.1 q.2)}
  have hclosed : IsClosed bad := by
    apply isClosed_le continuous_const
    exact (f.continuous.comp (continuous_subtype_val.comp continuous_snd)).dist
      (continuous_eval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hf : f ∉ Prod.fst '' bad := by
    rintro ⟨⟨g, x⟩, hx, rfl⟩
    exact (not_le_of_gt hδ) (by simpa [bad] using hx)
  filter_upwards [((isClosedMap_fst_of_compactSpace bad hclosed).isOpen_compl.mem_nhds hf)]
    with g hg x hx
  exact lt_of_not_ge fun hge ↦ hg ⟨(g, ⟨x, hx⟩), hge, rfl⟩

/-- A field is the closed locus of continuous functions in the complete
space of functions with uniform convergence on compact sets. A countable
compact exhaustion metrizes that ambient space. -/
private theorem polish_field_map [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    PolishSpace C(E,F) := by
  let sets : Set (Set E) := {K | IsCompact K}
  let toFunSpace : C(E,F) → UniformOnFun E F sets := fun f ↦ UniformOnFun.ofFun sets f
  have hind : IsInducing toFunSpace := by
    apply isInducing_iff_nhds.mpr
    intro f
    apply eq_of_forall_le_iff
    intro l
    change Tendsto id l (𝓝 f) ↔ l ≤ comap toFunSpace (𝓝 (toFunSpace f))
    rw [← Filter.map_le_iff_le_comap]
    change Tendsto id l (𝓝 f) ↔ Tendsto toFunSpace l (𝓝 (toFunSpace f))
    rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
    constructor
    · intro h K hK
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro δ hδ
      exact h.eventually (eventually_close_on_compact f hK hδ)
    · intro h
      exact tendsto_field_of_compact_bounds fun K hK ↦ Metric.tendstoUniformlyOn_iff.mp (h K hK)
  have hemb : IsClosedEmbedding toFunSpace := by
    refine ⟨⟨hind, fun f g h ↦ DFunLike.ext _ _ (congrFun h)⟩, ?_⟩
    have hr : Set.range toFunSpace =
        {u : UniformOnFun E F sets | Continuous (UniformOnFun.toFun sets u)} := by
      ext u
      exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ f.continuous, fun hu ↦ ⟨⟨_, hu⟩, rfl⟩⟩
    rw [hr]
    exact UniformOnFun.isClosed_setOfPred_continuous (IsCoherentWith.of_nhds exists_compact_mem_nhds)
  let K := CompactExhaustion.choice E
  let : Filter.IsCountablyGenerated (uniformity (UniformOnFun E F sets)) :=
    UniformOnFun.isCountablyGenerated_uniformity sets K.isCompact K.subset
      (fun _ h ↦ K.exists_superset_of_isCompact h)
  let : T2Space (UniformOnFun E F sets) := UniformOnFun.t2Space_of_covering (by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_sUnion.mpr ⟨{x}, isCompact_singleton, Set.mem_singleton x⟩)
  let : TopologicalSpace.IsCompletelyMetrizableSpace C(E,F) := hemb.IsCompletelyMetrizableSpace
  infer_instance

theorem polish_smoothFieldCode [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    PolishSpace (SmoothFieldCode E F) := by
  let _ (n : ℕ) : FiniteDimensional ℝ (E [×n]→L[ℝ] F) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  change PolishSpace (C(E,F) × ((n : ℕ) → C(E, E [×n]→L[ℝ] F)))
  have : PolishSpace C(E,F) := polish_field_map
  have (n : ℕ) : PolishSpace C(E,E [×n]→L[ℝ] F) := polish_field_map
  infer_instance

end Measureman

#print axioms Measureman.isClosed_smoothFieldCodes
#print axioms Measureman.polish_smoothFieldCode
