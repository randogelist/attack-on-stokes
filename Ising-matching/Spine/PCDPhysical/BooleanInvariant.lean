import Spine.PC31CriticalInvariant
import Spine.PCDPhysical.ConditionalAdmission
import Mathlib.Probability.Distributions.Bernoulli

/-! Local Set-Bernoulli to OpenAI-model-shaped Boolean-Bernoulli adapter.
The Boolean definitions below intentionally match OAI.CriticalZ3.Model
at the pinned external revision, but do not import or claim verification
against that external namespace. -/
namespace IsingMatching.PC31Physical
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open IsingMatching.PC31Invariant

abbrev BooleanBondConfig := Bond → Bool

noncomputable def propToBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

noncomputable def setToBool (ω : Configuration) : BooleanBondConfig :=
  fun e => propToBool (e ∈ ω)

def boolToSet (ω : BooleanBondConfig) : Configuration :=
  {e | ω e = true}

theorem PC31_SET_BOOL_TRUE (ω : Configuration) (e : Bond) :
    setToBool ω e = true ↔ e ∈ ω := by
  classical
  simp [setToBool, propToBool]

theorem PC31_PROP_BOOL_MEASURABLE : Measurable propToBool :=
  Measurable.of_discrete

theorem PC31_SET_BOOL_MEASURABLE : Measurable setToBool := by
  apply measurable_pi_lambda
  intro e
  exact PC31_PROP_BOOL_MEASURABLE.comp
    ((measurable_pi_apply e).comp MeasurableEquiv.setOfPred.symm.measurable)

theorem PC31_BOOL_SET_MEASURABLE : Measurable boolToSet := by
  let F : BooleanBondConfig → Bond → Prop := fun ω e => ω e = true
  have hf : Measurable F := by
    apply measurable_pi_lambda
    intro e
    exact (show Measurable (fun b : Bool => b = true) from
      Measurable.of_discrete).comp (measurable_pi_apply e)
  exact MeasurableEquiv.setOfPred.measurable.comp hf

theorem PC31_BOOL_SET_LEFT (ω : Configuration) : boolToSet (setToBool ω) = ω := by
  apply Set.ext
  intro e
  exact PC31_SET_BOOL_TRUE ω e

theorem PC31_SET_BOOL_RIGHT (ω : BooleanBondConfig) : setToBool (boolToSet ω) = ω := by
  classical
  funext e
  cases h : ω e <;> simp [setToBool, propToBool, boolToSet, h]

def booleanOpen (ω : BooleanBondConfig) (x y : Vertex) : Prop :=
  (∃ i : Fin 3, y = step x i ∧ ω (x,i) = true) ∨
  (∃ i : Fin 3, x = step y i ∧ ω (y,i) = true)

def booleanConnected (ω : BooleanBondConfig) (x y : Vertex) : Prop :=
  Relation.ReflTransGen (booleanOpen ω) x y

def booleanCluster (ω : BooleanBondConfig) (x : Vertex) : Set Vertex :=
  {y | booleanConnected ω x y}

def booleanInfiniteAt (x : Vertex) : Set BooleanBondConfig :=
  {ω | (booleanCluster ω x).Infinite}

noncomputable def booleanBondLaw (p : ℝ) : Measure BooleanBondConfig :=
  Measure.infinitePi (fun _ : Bond => bernoulliMeasure true false (parameter p))

theorem PC31_BOOLEAN_OPEN_EQ (ω : Configuration) (x y : Vertex) :
    booleanOpen (setToBool ω) x y ↔ OpenAdj ω x y := by
  simp only [booleanOpen, OpenAdj, PC31_SET_BOOL_TRUE]

theorem PC31_BOOLEAN_CONNECTED_EQ (ω : Configuration) (x y : Vertex) :
    booleanConnected (setToBool ω) x y ↔ Connected ω x y := by
  have he : booleanOpen (setToBool ω) = OpenAdj ω := by
    funext a b
    exact propext (PC31_BOOLEAN_OPEN_EQ ω a b)
  unfold booleanConnected Connected
  rw [he]

theorem PC31_BOOLEAN_EVENT_PREIMAGE :
    setToBool ⁻¹' booleanInfiniteAt (0 : Vertex) = infiniteOrigin := by
  apply Set.ext
  intro ω
  change (booleanCluster (setToBool ω) (0 : Vertex)).Infinite ↔
    (originCluster ω).Infinite
  have he : booleanCluster (setToBool ω) (0 : Vertex) = originCluster ω := by
    apply Set.ext
    intro x
    exact PC31_BOOLEAN_CONNECTED_EQ ω (0 : Vertex) x
  rw [he]

theorem PC31_PHYSICAL_INFINITE_MEASURABLE : MeasurableSet infiniteOrigin := by
  rw [PCD_ORIGIN_INFINITE_EQ_IINTER]
  apply MeasurableSet.iInter
  intro n
  rw [show oneArm (n+1) = localRestriction (n+1) ⁻¹' localConnectedEvent (n+1)
    from PC31_LOCAL_EVENT_TRANSPORT (n+1)]
  exact (PCD_LOCAL_CONNECTED_EVENT_MEASURABLE (n+1)).preimage
    (PCD_LOCAL_RESTRICTION_MEASURABLE (n+1))

theorem PC31_BOOLEAN_EVENT_MEASURABLE : MeasurableSet (booleanInfiniteAt (0 : Vertex)) := by
  have he : booleanInfiniteAt (0 : Vertex) = boolToSet ⁻¹' infiniteOrigin := by
    apply Set.ext
    intro ω
    have h := Set.ext_iff.mp PC31_BOOLEAN_EVENT_PREIMAGE (boolToSet ω)
    change setToBool (boolToSet ω) ∈ booleanInfiniteAt (0 : Vertex) ↔
      boolToSet ω ∈ infiniteOrigin at h
    rw [PC31_SET_BOOL_RIGHT] at h
    exact h
  rw [he]
  exact PC31_PHYSICAL_INFINITE_MEASURABLE.preimage PC31_BOOL_SET_MEASURABLE

/-- Coordinatewise Prop-to-Bool relabeling commutes with the genuine
countable product; the one-coordinate Bernoulli laws push forward exactly. -/
theorem PC31_BOOLEAN_LAW_MAP (p : ℝ) :
    (bondLaw (parameter p)).map setToBool = booleanBondLaw p := by
  unfold bondLaw booleanBondLaw
  rw [setBernoulli_eq_map]
  simp only [Set.mem_univ]
  rw [Measure.map_map PC31_SET_BOOL_MEASURABLE MeasurableEquiv.setOfPred.measurable]
  have hc : setToBool ∘ (fun a : Bond → Prop => {e | a e}) =
      fun a e => propToBool (a e) := rfl
  rw [hc]
  change ((Measure.infinitePi (fun _ : Bond =>
    bernoulliMeasure True False (parameter p))).map
      (fun a e => propToBool (a e))) =
    Measure.infinitePi (fun _ : Bond => bernoulliMeasure true false (parameter p))
  rw [Measure.infinitePi_map_pi (fun _ => PC31_PROP_BOOL_MEASURABLE)]
  congr 1
  funext i
  rw [map_bernoulliMeasure' True False PC31_PROP_BOOL_MEASURABLE]
  simp [propToBool]

noncomputable def physicalInvariant : Observation :=
  ofMeasure (fun p => bondLaw (parameter p)) infiniteOrigin

noncomputable def booleanInvariant : Observation :=
  ofMeasure booleanBondLaw (booleanInfiniteAt (0 : Vertex))

theorem PC31_SAME_BOOLEAN_INVARIANT :
    SameObservation physicalInvariant booleanInvariant :=
  same_of_map _ _ _ _ setToBool PC31_SET_BOOL_MEASURABLE
    PC31_BOOLEAN_EVENT_MEASURABLE (fun p _ => PC31_BOOLEAN_LAW_MAP p)
    PC31_BOOLEAN_EVENT_PREIMAGE

theorem PC31_PHYSICAL_INVARIANT_CRITICAL :
    critical physicalInvariant = physicalPC31 := by
  unfold critical physicalPC31 IsingCriticality.pcInf
  congr 1
  apply Set.ext
  intro p
  change (p ∈ Set.Icc 0 1 ∧ 0 < bondLaw (parameter p) infiniteOrigin) ↔
    (p ∈ Set.Icc 0 1 ∧ 0 < physicalTheta p)
  unfold physicalTheta Measure.real
  constructor
  · rintro ⟨hp,hpos⟩
    exact ⟨hp, ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top _ _)⟩
  · rintro ⟨hp,hpos⟩
    exact ⟨hp, (ENNReal.toReal_pos_iff.mp hpos).1⟩

theorem PC31_BOOLEAN_CRITICAL_EQ :
    physicalPC31 = critical booleanInvariant :=
  PC31_PHYSICAL_INVARIANT_CRITICAL.symm.trans
    (critical_eq_of_same _ _ PC31_SAME_BOOLEAN_INVARIANT)

theorem PC31_ORDERED_BOOLEAN_INVARIANT :
    pcdOrderedValue pcdBondBoxes = critical booleanInvariant :=
  PC31_ORDERED_PHYSICAL.trans PC31_BOOLEAN_CRITICAL_EQ

theorem PC31_BOOLEAN_CRITICAL_VANISHING_IFF :
    CriticalVanishing booleanInvariant ↔ physicalTheta physicalPC31 = 0 := by
  unfold CriticalVanishing
  have hc := critical_eq_of_same _ _ PC31_SAME_BOOLEAN_INVARIANT
  rw [← hc]
  have hp : critical physicalInvariant ∈ Set.Icc (0 : ℝ) 1 := by
    rw [PC31_PHYSICAL_INVARIANT_CRITICAL]
    have hi := PC31_CONDITIONAL_THETA PC31_PHYSICAL_TRANSPORT
    have he : physicalPC31 = IsingCriticality.pcInf (pcdBoxInf pcdBondBoxes) := by
      unfold physicalPC31 IsingCriticality.pcInf
      congr 1
      apply Set.ext
      intro q
      change (q ∈ Set.Icc 0 1 ∧ 0 < physicalTheta q) ↔
        (q ∈ Set.Icc 0 1 ∧ 0 < pcdBoxInf pcdBondBoxes q)
      constructor
      · rintro ⟨hq,h⟩
        exact ⟨hq, by rw [← hi q hq]; exact h⟩
      · rintro ⟨hq,h⟩
        exact ⟨hq, by rw [hi q hq]; exact h⟩
    rw [he]
    exact PC31_BOX_INF_PROPERTIES.2.2.2.2.2
  rw [← PC31_SAME_BOOLEAN_INVARIANT (critical physicalInvariant) hp]
  rw [PC31_PHYSICAL_INVARIANT_CRITICAL]
  change bondLaw (parameter physicalPC31) infiniteOrigin = 0 ↔
    (bondLaw (parameter physicalPC31)).real infiniteOrigin = 0
  exact measureReal_eq_zero_iff.symm

end IsingMatching.PC31Physical
