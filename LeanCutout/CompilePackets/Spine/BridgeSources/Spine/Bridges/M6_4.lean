import Spine.Bridges.Prelude
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # M6.4 · GGH_OPEN_RADIAL_COMPONENTS_COUNTABLE

Scope. Let D be the open exact admitted set in the stated data topology. Fix a smooth unit
direction θ and define Oθ={t∈ℝ : exp(t)θ∈D}. Radial composition is continuous.

Registered identity. O_θ={t:exp(t)θ∈D} is open and its finite interval endpoints form a
countable null subset of ℝ.

Proof status in the dossier. Derived on the registered inputs. The local lemma proves the
topology pullback. Rational indexing, singleton nullity and the classification of real open
components provide the remaining steps; a ray may have no finite endpoint.

Dossier: endpoints/subspines/M6.4.md
-/

namespace AttackOnStokes.Bridges.M6_4

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (D : Type*) where
  admittedLog : D → Set ℝ

variable {D : Type*} (ctx : Context D)

/-- The finite ends of all open components on this ray, in log coordinates. -/
def Context.finiteEndpoints (direction : D) : Set ℝ :=
  ⋃ t ∈ ctx.admittedLog direction, frontier (connectedComponentIn (ctx.admittedLog direction) t)

/-- At fixed direction θ, the admitted log-amplitudes form an open subset O_θ of ℝ. Inputs:
IsOpen.preimage_of_continuous. -/
def step1 : Prop :=
  ∀ direction, IsOpen (ctx.admittedLog direction)

/-- The finite endpoints of those components form a countable Lebesgue-null subset of ℝ. Inputs: S1. -/
def step2 : Prop :=
  ∀ direction, (ctx.finiteEndpoints direction).Countable ∧ MeasureTheory.volume (ctx.finiteEndpoints
    direction) = 0

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ direction, IsOpen (ctx.admittedLog direction) ∧ (ctx.finiteEndpoints direction).Countable ∧
    MeasureTheory.volume (ctx.finiteEndpoints direction) = 0

open Set in
private theorem countableFrontier {s : Set ℝ} (hs : IsPreconnected s) :
    (frontier s).Countable := by
  let a := sInf s
  let b := sSup s
  have cases := hs.mem_intervals
  change s ∈ ({Icc a b, Ico a b, Ioc a b, Ioo a b, Ici a, Ioi a, Iic b, Iio b, univ, ∅} : Set (Set ℝ)) at cases
  rcases cases with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · by_cases hab : a ≤ b
    · simp [frontier_Icc hab]
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  · by_cases hab : a < b
    · simp [frontier_Ico hab]
    · simp [Ico_eq_empty_of_le (le_of_not_gt hab)]
  · by_cases hab : a < b
    · simp [frontier_Ioc hab]
    · simp [Ioc_eq_empty_of_le (le_of_not_gt hab)]
  · by_cases hab : a < b
    · simp [frontier_Ioo hab]
    · simp [Ioo_eq_empty_of_le (le_of_not_gt hab)]
  all_goals simp

open Set in
private theorem countableEnds (s : Set ℝ) (hs : IsOpen s) :
    (⋃ t ∈ s, frontier (connectedComponentIn s t)).Countable := by
  let components := connectedComponentIn s '' s
  have disjoint : components.PairwiseDisjoint id := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    exact hxy ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  have hc : components.Countable := disjoint.countable_of_isOpen
    (by rintro _ ⟨x, hx, rfl⟩; exact hs.connectedComponentIn)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, mem_connectedComponentIn hx⟩)
  have hu : (⋃ c ∈ components, frontier c).Countable := hc.biUnion (by
    rintro _ ⟨x, hx, rfl⟩
    exact countableFrontier isPreconnected_connectedComponentIn)
  exact hu.mono (by
    intro z hz
    obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨x, hx, rfl⟩, hz⟩)

/-- Pulling an open admitted set back along a continuous family of radial
paths gives countably many finite component endpoints on each path. -/
theorem ofOpenRadialPreimage {A : Type*} [TopologicalSpace A] (admitted : Set A)
    (hopen : IsOpen admitted) (path : D → ℝ → A) (hpath : ∀ θ, Continuous (path θ)) :
    conclusion (⟨fun θ => path θ ⁻¹' admitted⟩ : Context D) := by
  intro θ
  have ho := hopen.preimage (hpath θ)
  have hc := countableEnds _ ho
  exact ⟨ho, hc, hc.measure_zero _⟩

/-- The admitted log-amplitudes along every real exponential ray satisfy M6.4. -/
theorem ofOpenAdmitted {A : Type*} [TopologicalSpace A] [SMul ℝ A] [ContinuousSMul ℝ A]
    (admitted : Set A) (hopen : IsOpen admitted) :
    conclusion (⟨fun θ : A => {t : ℝ | Real.exp t • θ ∈ admitted}⟩ : Context A) :=
  ofOpenRadialPreimage admitted hopen (fun θ t => Real.exp t • θ)
    (fun θ => Real.continuous_exp.smul continuous_const)

end

end AttackOnStokes.Bridges.M6_4
