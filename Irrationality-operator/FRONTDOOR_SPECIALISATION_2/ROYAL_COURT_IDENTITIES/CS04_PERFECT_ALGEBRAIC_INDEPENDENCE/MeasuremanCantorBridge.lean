import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.ZeroDimensionalCantor
import BTierLeanTreeMirror.MMSM.PrefixTightness
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Royal Court — Strong Measureman exception bridge

This module uses the actual MMSM Model, FrontierAt, PrefixTightness, and
infiniteBudget_null_of_prefixTightness declarations. The parameter set is
supplied by the certified KINGS_ZERO_DIMENSIONAL_CANTOR_FDSP2 theorem.

The orbit hypotheses are explicit. In a physical T3 application they must
be proved by the real canonical Galerkin translation equivariance, the
Ehrenfest obstruction for each translated datum, and (in the marginal
route) the fixed Gaussian marginal's absolute continuity. The abstract
bridge neither asserts a stopped witness nor closes T3 fixed-law coverage.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open MeasureTheory Set Filter
open scoped Cardinal ENNReal
open BTierLeanTreeMirror.MMSM
universe u v

/-- An exceptional family is measured under the fixed input law, not under
an artificially chosen law supported on the Cantor set. -/
structure MeasuremanCantorConclusion (K : Type u) [Field K] [Algebra K ℂ]
    (b : ℕ) (hb : 2 ≤ b) {D : Type} [MetricSpace D] [MeasurableSpace D]
    (μ : Measure D) (M : Model.{0,v} D) (orbit : ℝ → D) (P : Set ℝ) : Prop where
  kings : ZeroDimensionalCantorConclusion K b hb P
  fdsp2 : ∀ x ∈ P, ∃ c : FrontdoorCode b 0,
    value b c.val = x ∧ FDSP2AllCodeIndependence b c hb
  image_nonregular : orbit '' P ⊆ M.regularᶜ
  image_cardinality : Cardinal.mk (orbit '' P) = Cardinal.continuum
  image_dimension : dimH (orbit '' P) = 0
  image_compact : IsCompact (orbit '' P)
  image_null : μ (orbit '' P) = 0

private theorem measureman_cantor_from_null (K : Type u) [Field K] [Algebra K ℂ]
    (b : ℕ) (hb : 2 ≤ b) {D : Type} [MetricSpace D] [MeasurableSpace D]
    (μ : Measure D) (M : Model.{0,v} D) (orbit : ℝ → D)
    (L : ℝ≥0) (hLip : LipschitzOnWith L orbit (H b 0))
    (hInj : InjOn orbit (H b 0))
    (hBad : ∀ x ∈ H b 0, orbit x ∉ M.regular)
    (P : Set ℝ) (hP : ZeroDimensionalCantorConclusion K b hb P)
    (hFDSP : ∀ x ∈ P, ∃ c : FrontdoorCode b 0,
      value b c.val = x ∧ FDSP2AllCodeIndependence b c hb)
    (hNull : μ (orbit '' P) = 0) :
    MeasuremanCantorConclusion K b hb μ M orbit P := by
  have hsub : orbit '' P ⊆ M.regularᶜ := by
    rintro a ⟨x,hx,rfl⟩
    exact hBad x (hP.subset hx)
  have hc : Cardinal.mk (orbit '' P) = Cardinal.continuum :=
    (Cardinal.mk_image_eq_of_injOn orbit P (hInj.mono hP.subset)).trans hP.cardinality
  have hd : dimH (orbit '' P) = 0 :=
    le_antisymm ((hLip.mono hP.subset).dimH_image_le.trans_eq hP.dimension) bot_le
  have hcompact : IsCompact (orbit '' P) :=
    hP.cantor.compact.image_of_continuousOn (hLip.mono hP.subset).continuousOn
  exact ⟨hP,hFDSP,hsub,hc,hd,hcompact,hNull⟩

/-- If the prescribed Measureman frontier has full mass, the Cantor-indexed
family of nonregular stopped witnesses can still be uncountable and null. -/
theorem KINGS_MEASUREMAN_FRONTIER_CANTOR (K : Type u) [Field K] [Algebra K ℂ]
    [Countable K] (b : ℕ) (hb : 2 ≤ b) {D : Type} [MetricSpace D] [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model.{0,v} D)
    (hfront : FrontierAt μ M) (orbit : ℝ → D)
    (L : ℝ≥0) (hLip : LipschitzOnWith L orbit (H b 0))
    (hInj : InjOn orbit (H b 0))
    (hBad : ∀ x ∈ H b 0, orbit x ∉ M.regular) :
    ∃ P : Set ℝ, MeasuremanCantorConclusion K b hb μ M orbit P := by
  obtain ⟨P,hP,hFDSP⟩ := KINGS_ZERO_DIMENSIONAL_CANTOR_FDSP2 K b hb
  have hsub : orbit '' P ⊆ M.regularᶜ := by
    rintro a ⟨x,hx,rfl⟩
    exact hBad x (hP.subset hx)
  have hNull : μ (orbit '' P) = 0 :=
    measure_mono_null hsub (frontier_null_exceptions μ M hfront).1
  exact ⟨P,measureman_cantor_from_null K b hb μ M orbit L hLip hInj hBad
    P hP hFDSP hNull⟩

/-- This route uses the actual Measureman prefix-tightness criterion for the
infinite-action event, with an explicit orbit-to-budget attachment. -/
theorem KINGS_MEASUREMAN_PREFIX_CANTOR (K : Type u) [Field K] [Algebra K ℂ]
    [Countable K] (b : ℕ) (hb : 2 ≤ b) {D : Type} [MetricSpace D] [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model.{0,v} D)
    (Binf : D → ℝ≥0∞) (C : ℕ → D → ℝ≥0∞)
    (hBelow : ∀ n a, C n a ≤ Binf a)
    (hEscape : ∀ a, Binf a = ∞ → Tendsto (fun n => C n a) atTop (𝓝 ∞))
    (hTight : PrefixTightness μ C) (orbit : ℝ → D)
    (L : ℝ≥0) (hLip : LipschitzOnWith L orbit (H b 0))
    (hInj : InjOn orbit (H b 0))
    (hBad : ∀ x ∈ H b 0, orbit x ∉ M.regular)
    (hBudget : ∀ x ∈ H b 0, Binf (orbit x) = ∞) :
    ∃ P : Set ℝ, MeasuremanCantorConclusion K b hb μ M orbit P := by
  obtain ⟨P,hP,hFDSP⟩ := KINGS_ZERO_DIMENSIONAL_CANTOR_FDSP2 K b hb
  have hsub : orbit '' P ⊆ {a | Binf a = ∞} := by
    rintro a ⟨x,hx,rfl⟩
    exact hBudget x (hP.subset hx)
  have hNull : μ (orbit '' P) = 0 :=
    measure_mono_null hsub (infiniteBudget_null_of_prefixTightness μ Binf C
      hBelow hEscape hTight)
  exact ⟨P,measureman_cantor_from_null K b hb μ M orbit L hLip hInj hBad
    P hP hFDSP hNull⟩

/-- A single absolutely continuous real marginal is enough for nullity
of a compact zero-dimensional orbit image, provided its readout along
the parameter is Lipschitz. This does not assume global Measureman coverage. -/
theorem KINGS_MEASUREMAN_MARGINAL_CANTOR (K : Type u) [Field K] [Algebra K ℂ]
    [Countable K] (b : ℕ) (hb : 2 ≤ b) {D : Type} [MetricSpace D] [MeasurableSpace D]
    (μ : Measure D) (M : Model.{0,v} D) (orbit : ℝ → D)
    (L : ℝ≥0) (hLip : LipschitzOnWith L orbit (H b 0))
    (hInj : InjOn orbit (H b 0))
    (hBad : ∀ x ∈ H b 0, orbit x ∉ M.regular)
    (q : D → ℝ) (hq : Measurable q)
    (hAC : Measure.map q μ ≪ (volume : Measure ℝ))
    (Lq : ℝ≥0) (hproj : LipschitzOnWith Lq (q ∘ orbit) (H b 0)) :
    ∃ P : Set ℝ, MeasuremanCantorConclusion K b hb μ M orbit P := by
  obtain ⟨P,hP,hFDSP⟩ := KINGS_ZERO_DIMENSIONAL_CANTOR_FDSP2 K b hb
  let V : Set ℝ := (q ∘ orbit) '' P
  have hd : dimH V = 0 :=
    le_antisymm ((hproj.mono hP.subset).dimH_image_le.trans_eq hP.dimension) bot_le
  have hc : IsCompact V :=
    hP.cantor.compact.image_of_continuousOn (hproj.mono hP.subset).continuousOn
  have hm : MeasurableSet V := hc.isClosed.measurableSet
  have hvol : volume V = 0 := by
    have hl : dimH V < ((1 : NNReal) : ENNReal) := by
      rw [hd]
      norm_num
    have hzero := hausdorffMeasure_of_dimH_lt (s := V) (d := 1) hl
    simpa only [NNReal.coe_one, hausdorffMeasure_real] using hzero
  have hmap : (Measure.map q μ) V = 0 := hAC hvol
  have hpre : μ (q ⁻¹' V) = 0 := by
    rw [← Measure.map_apply hq hm]
    exact hmap
  have hsub : orbit '' P ⊆ q ⁻¹' V := by
    rintro a ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  have hNull : μ (orbit '' P) = 0 := measure_mono_null hsub hpre
  exact ⟨P,measureman_cantor_from_null K b hb μ M orbit L hLip hInj hBad
    P hP hFDSP hNull⟩

#print axioms KINGS_MEASUREMAN_FRONTIER_CANTOR
#print axioms KINGS_MEASUREMAN_PREFIX_CANTOR
#print axioms KINGS_MEASUREMAN_MARGINAL_CANTOR

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
end
