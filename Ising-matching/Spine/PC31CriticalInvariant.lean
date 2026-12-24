import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Common critical-cut invariant for independently constructed probability
models. Equality of order parameters is transported, not assumed by naming
two thresholds alike. -/
namespace IsingMatching.PC31Invariant
open Set MeasureTheory
open scoped ENNReal

structure Observation where
  mass : ℝ → ℝ≥0∞

noncomputable def critical (X : Observation) : ℝ :=
  sInf {p : ℝ | p ∈ Icc 0 1 ∧ 0 < X.mass p}

def CriticalVanishing (X : Observation) : Prop :=
  X.mass (critical X) = 0

def SameObservation (X Y : Observation) : Prop :=
  ∀ p ∈ Icc (0 : ℝ) 1, X.mass p = Y.mass p

noncomputable def ofMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) (A : Set Ω) : Observation :=
  ⟨fun p => μ p A⟩

theorem critical_eq_of_same (X Y : Observation) (h : SameObservation X Y) :
    critical X = critical Y := by
  unfold critical
  congr 1
  apply Set.ext
  intro p
  change (p ∈ Icc 0 1 ∧ 0 < X.mass p) ↔
    (p ∈ Icc 0 1 ∧ 0 < Y.mass p)
  constructor
  · rintro ⟨hp,hpos⟩
    exact ⟨hp, by rw [← h p hp]; exact hpos⟩
  · rintro ⟨hp,hpos⟩
    exact ⟨hp, by rw [h p hp]; exact hpos⟩

theorem criticalVanishing_iff_of_same (X Y : Observation)
    (h : SameObservation X Y) (hp : critical X ∈ Icc (0 : ℝ) 1) :
    CriticalVanishing X ↔ CriticalVanishing Y := by
  unfold CriticalVanishing
  rw [h (critical X) hp, critical_eq_of_same X Y h]

/-- Concrete law and event transport imply equality of the entire order
parameter. This is the only abstract comparison interface needed. -/
theorem same_of_map {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : ℝ → Measure Ω) (ν : ℝ → Measure Ξ)
    (A : Set Ω) (B : Set Ξ) (f : Ω → Ξ)
    (hf : Measurable f) (hB : MeasurableSet B)
    (hmap : ∀ p ∈ Icc (0 : ℝ) 1, (μ p).map f = ν p)
    (hevent : f ⁻¹' B = A) :
    SameObservation (ofMeasure μ A) (ofMeasure ν B) := by
  intro p hp
  change μ p A = ν p B
  rw [← hmap p hp, Measure.map_apply hf hB, hevent]

end IsingMatching.PC31Invariant
