import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS03_MULTIBLOCK_POLYNOMIAL_NOWHERE_DENSE.NATIVE_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.supplication_06.PerfectFusion
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS05_EXACT_TRANSCENDENCE_SPECTRUM.supplication_01.IndependentDegree
import FDSP2_HYPERTRANSCENDENCE.Spine.AllCharacters
import Frontdoor.ProjectAssembly
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Zero-dimensional continuum-transcendence Cantor theorem

A focused specialization of Royal Court. Unlike the full analytic-subset
spectrum root, this starts from the already perfect FRONTDOOR carrier
H(b,0), using Mathlib's standard perfect-set Cantor embedding directly.
The countable-relations fusion is then supplied by CS04 and the numerical
nowhere-dense polynomial relation theorem by CS03.

The numerical joint independence is across all distinct (parameter,index)
labels over a countable coefficient field. It is not inferred by evaluating
a function-germ independence theorem. The latter is provided separately
for every code underlying a point of the resulting Cantor set.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open MeasureTheory
open scoped Cardinal BigOperators ENNReal
universe u

/-- All conclusions refer to the same perfect carrier P. -/
structure ZeroDimensionalCantorConclusion (K : Type u) [Field K]
    [Algebra K ℂ] (b : ℕ) (hb : 2 ≤ b) (P : Set ℝ) : Prop where
  subset : P ⊆ H b 0
  cantor : RCCantorCopy P
  cardinality : Cardinal.mk P = Cardinal.continuum
  dimension : dimH P = 0
  zero_measure : volume P = 0
  zero_intersection_measure : ∀ U : Set ℝ, volume (P ∩ U) = 0
  numerical_joint_independence :
    AlgebraicIndependent K (rcFamily (rcReadout b 0 hb le_rfl zero_le_one) P)
  full_transcendence_degree :
    rcDegree K (rcReadout b 0 hb le_rfl zero_le_one) P = Cardinal.continuum
  subset_transcendence_degree : ∀ T : Set ℝ, T ⊆ P → T.Nonempty →
    rcDegree K (rcReadout b 0 hb le_rfl zero_le_one) T =
      max Cardinal.aleph0 (Cardinal.mk T)
  subset_dimension : ∀ T : Set ℝ, T ⊆ P → dimH T = 0

set_option maxHeartbeats 2000000 in
/-- The real parameter set has zero Hausdorff dimension and zero Lebesgue
measure, yet every indexed deformed odd primitive L-value on it is jointly
algebraically independent over the given countable field. -/
theorem KINGS_ZERO_DIMENSIONAL_CANTOR (K : Type u) [Field K]
    [Algebra K ℂ] [Countable K] (b : ℕ) (hb : 2 ≤ b) :
    ∃ P : Set ℝ, ZeroDimensionalCantorConclusion K b hb P := by
  let F := rcReadout b 0 hb le_rfl zero_le_one
  have hfront := frontdoor_native b hb
  have hH : (H b 0).Nonempty :=
    ⟨alpha b, hfront.anchor 0 le_rfl zero_le_one⟩
  obtain ⟨f, hfsub, hfcont, hfinj⟩ :=
    (hfront.perfect 0 le_rfl zero_le_one).exists_nat_bool_injection hH
  let Q : Set ℝ := Set.range f
  have hQ : RCCantorCopy Q := cs04_cantorCopy_range f hfcont hfinj
  have hND : RCBlockNowhereDense K F Q :=
    cs03_native K b 0 hb le_rfl zero_le_one Q hfsub hQ.compact hQ.perfect
      (cs04_cantor_nonempty hQ)
  obtain ⟨P,hPQ,hP,hAI⟩ := cs04_perfectFusion_native K F Q hQ hND
  have hPH : P ⊆ H b 0 := hPQ.trans hfsub
  have hcard := cs04_cantor_card hP
  have hdim : dimH P = 0 := by
    apply le_antisymm ?_ bot_le
    calc
      dimH P ≤ dimH (H b 0) := dimH_mono hPH
      _ = 0 := by simpa using hfront.dimension 0 le_rfl zero_le_one
  have hvol : volume P = 0 := by
    have hl : dimH P < ((1 : NNReal) : ENNReal) := by
      rw [hdim]
      norm_num
    have hzero := hausdorffMeasure_of_dimH_lt (s := P) (d := 1) hl
    simpa only [NNReal.coe_one, hausdorffMeasure_real] using hzero
  have hdegrees (T : Set ℝ) (hTP : T ⊆ P) (hT : T.Nonempty) :
      rcDegree K F T = max Cardinal.aleph0 (Cardinal.mk T) :=
    cs05_degree_nonempty K F P T hTP hAI hT
  refine ⟨P, {
    subset := hPH
    cantor := hP
    cardinality := hcard
    dimension := hdim
    zero_measure := hvol
    zero_intersection_measure := ?_
    numerical_joint_independence := hAI
    full_transcendence_degree := ?_
    subset_transcendence_degree := hdegrees
    subset_dimension := ?_
  }⟩
  · intro U
    apply le_antisymm ?_ bot_le
    calc
      volume (P ∩ U) ≤ volume P := measure_mono Set.inter_subset_left
      _ = 0 := hvol
  · rw [hdegrees P Set.Subset.rfl (cs04_cantor_nonempty hP), hcard,
      max_eq_right Cardinal.aleph0_le_continuum]
  · intro T hTP
    apply le_antisymm ?_ bot_le
    exact (dimH_mono hTP).trans_eq hdim

/-- For every real parameter in the same carrier, some admissible code
represents it and satisfies the independent FDSP2 functional theorem.
The numerical conclusion above does not rely on functional specialization. -/
def FDSP2AllCodeIndependence (b : ℕ) (c : FrontdoorCode b 0) (hb : 2 ≤ b) : Prop :=
  letI : IsDomain (AllCharacterGenerated b c.val) := all_character_generated_domain hb c.property
  AlgebraicIndependent (allCharacterCoefficientField b c.val) (allCharacterJetValue b c.val)

theorem KINGS_ZERO_DIMENSIONAL_CANTOR_FDSP2 (K : Type u) [Field K]
    [Algebra K ℂ] [Countable K] (b : ℕ) (hb : 2 ≤ b) :
    ∃ P : Set ℝ, ZeroDimensionalCantorConclusion K b hb P ∧
      ∀ x ∈ P, ∃ c : FrontdoorCode b 0,
        value b c.val = x ∧ FDSP2AllCodeIndependence b c hb := by
  obtain ⟨P,hP⟩ := KINGS_ZERO_DIMENSIONAL_CANTOR K b hb
  refine ⟨P,hP,?_⟩
  intro x hx
  obtain ⟨c,hc,he⟩ := hP.subset hx
  refine ⟨⟨c,hc⟩,he,?_⟩
  exact FDSP2_HYPERTRANSCENDENCE_ALL_CHARACTERS b 0 ⟨c,hc⟩ hb

#print axioms KINGS_ZERO_DIMENSIONAL_CANTOR
#print axioms KINGS_ZERO_DIMENSIONAL_CANTOR_FDSP2

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
end
