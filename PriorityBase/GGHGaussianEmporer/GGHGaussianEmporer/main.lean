import GGHGaussianEmporer.Spine.Algebra
import GGHGaussianEmporer.Spine.Observation
import GGHGaussianEmporer.Spine.Mass
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.AE

/-!
# GGH Gaussian–Emporer reduction, BX09–BX17

The root is a conditional fixed-law equivalence. There is no assumption
of regularity or of the decay under investigation in the equivalence.
The data needed to identify the PDE, Gaussian and spectral inputs are
listed in the package README. All horizons use one law.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace GGHGaussianEmporer

variable {S X Ω : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure S} [IsFiniteMeasure μ] {ν : Measure X} [IsFiniteMeasure ν]
  {π₆ : Measure Ω}

theorem admission (μ : Measure S) [IsFiniteMeasure μ] (D : Set S) :
    (∀ᵐ a ∂μ, a ∈ D) ↔ μ.real Dᶜ = 0 := by
  exact ae_iff.trans (measureReal_eq_zero_iff (measure_ne_top μ Dᶜ)).symm

/-- Cutoff transfer, fixed-angle response and admission in one window.
X is the space of triples, Ω the space of originals and fresh copies. -/
theorem window [IsFiniteMeasure π₆]
    {A B : Set X} (D : Set S) (d : Cutoff.Data X A B)
    {full : ℝ} {V : ℕ → ℝ}
    (h : Mass (μ.real Dᶜ) (∫ x, Cutoff.binary A B x ∂ν) full V)
    (law : Rotation.Law π₆ full V)
    (stat_meas : ∀ n, AEStronglyMeasurable (d.stat n) ν)
    (sample : ℕ → Ω → Bool → Bool → Bool → X)
    (align : ∀ k : ℕ, 0 < k → ∀ (x : Ω) (a b c : Bool),
      Cutoff.binary A B (sample k x a b c) =
        (law.corners k (if c then 0 else 1) x a b : ℝ))
    (meas : ∀ k : ℕ, 0 < k → ∀ n,
      AEStronglyMeasurable (Observation.square d (sample k) n) π₆) :
    ((∀ᵐ a ∂μ, a ∈ D) ↔ Tendsto (fun n => ∫ x, d.stat n x ∂ν) atTop (𝓝 0)) ∧
    ((∀ᵐ a ∂μ, a ∈ D) ↔ SmallRotation V) ∧
    (∀ k : ℕ, 0 < k → Tendsto
      (fun n => ∫ x, Observation.square d (sample k) n x ∂π₆) atTop (𝓝 (V k))) := by
  refine ⟨?_, (admission μ D).trans (h.rotation_iff law), ?_⟩
  · have hl := Cutoff.expectation d ν stat_meas
    rw [admission μ D, h.delta_iff]
    constructor
    · intro hz
      rw [hz] at hl
      exact hl
    · exact fun hz => tendsto_nhds_unique hl hz
  · exact fun k hk => Observation.limit law d k hk (sample k) (align k hk) (meas k hk)

/-- Index m denotes the positive horizon m+1 throughout the family.
The order of quantifiers is fixed law, all windows, then the response test. -/
theorem main (D : ℕ → Set S) {δ full : ℕ → ℝ} {V : ℕ → ℕ → ℝ}
    (h : ∀ m, Mass (μ.real (D m)ᶜ) (δ m) (full m) (V m))
    (law : ∀ m, Rotation.Law π₆ (full m) (V m)) :
    (∀ᵐ a ∂μ, ∀ m, a ∈ D m) ↔ ∀ m, SmallRotation (V m) := by
  rw [ae_all_iff]
  exact forall_congr' fun m => (admission μ (D m)).trans ((h m).rotation_iff (law m))

/-- The outstanding analytic decay is a visible hypothesis here. -/
theorem from_blocks (D : ℕ → Set S) {δ full : ℕ → ℝ} {V B : ℕ → ℕ → ℝ}
    (h : ∀ m, Mass (μ.real (D m)ᶜ) (δ m) (full m) (V m))
    (law : ∀ m, Rotation.Law π₆ (full m) (V m))
    (hm : ∀ m, Dyadic.MehlerBound (B m) (V m))
    (decay : ∀ m, Tendsto (Dyadic.scaled (B m)) atTop (𝓝 0)) :
    ∀ᵐ a ∂μ, ∀ m, a ∈ D m := by
  rw [ae_all_iff]
  exact fun m => (admission μ (D m)).mpr ((h m).block_suffices (law m) (hm m) (decay m))

end GGHGaussianEmporer
