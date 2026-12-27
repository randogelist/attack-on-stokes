import MMSMGaussianFinal.Spine.Response
import BTierLeanTreeMirror.QUANTUM_EXCLUSION.MMSMBridge

/-! Exact bridge to the registered action at one fixed viscosity. -/
noncomputable section
open MeasureTheory Filter GGHGaussianEmporer
open BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped Topology
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u v
variable {E : Type u} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
variable (μ : Measure E) [IsProbabilityMeasure μ] (A : ActionProfile E)

/-- Index n denotes the physical window ending at n + 1. -/
def RotationTest : Prop :=
  ∀ n : ℕ, SmallRotation (response μ (finiteRegularity A n))

theorem zero_iff_windows_ae :
    ZeroDefect μ A ↔ (∀ᵐ x ∂μ, ∀ n, x ∈ finiteRegularity A n) :=
  (ae_iff (μ := μ) (p := fun x => ∀ n, x ∈ finiteRegularity A n)).symm

/-- Every horizon uses a single complete resampling of the three inputs. -/
theorem zero_iff_resampling
    (p : ∀ n, ResamplingBounds μ (finiteRegularity A n)) :
    ZeroDefect μ A ↔ ∀ n, response μ (finiteRegularity A n) 1 = 0 := by
  rw [zero_iff_windows_ae μ A, ae_all_iff]
  exact forall_congr' fun n =>
    (GGHGaussianEmporer.admission μ (finiteRegularity A n)).trans (p n).zero_iff

/-- The two sides use exactly the same finite-action events. -/
theorem zero_iff_rotation
    (p : ∀ n, Inputs μ (finiteRegularity A n)) :
    ZeroDefect μ A ↔ RotationTest μ A := by
  exact (zero_iff_windows_ae μ A).trans (GGHGaussianEmporer.main (μ := μ) (π₆ := sixLaw μ)
    (finiteRegularity A)
    (δ := fun n => delta μ (finiteRegularity A n))
    (full := fun n => interaction μ (finiteRegularity A n))
    (V := fun n => response μ (finiteRegularity A n))
    (fun n => (p n).mass) (fun n => (p n).law))

theorem cell_iff (M : MMSM.Model.{u,v} E)
    (identify : regularityDomain A = M.regular)
    (meas : MeasurableSet M.admitted)
    (sound : M.admitted ⊆ M.regular)
    (p : ∀ n, Inputs μ (finiteRegularity A n)) :
    MMSM.FrontierAt μ M ↔
      RotationTest μ A ∧ μ (M.regular \ M.admitted) = 0 := by
  rw [frontier_iff_quantum_exclusion_and_null_gap μ M A identify meas sound,
    zero_iff_rotation μ A p]

/-- A sufficient route using the normalized degree-block estimate.
The Mehler majorant is attached to the very same response as the endpoint. -/
theorem rotation_of_blocks
    (p : ∀ n, Inputs μ (finiteRegularity A n))
    (B : ℕ → ℕ → ℝ)
    (hm : ∀ n, Dyadic.MehlerBound (B n) (response μ (finiteRegularity A n)))
    (decay : ∀ n, Tendsto (Dyadic.scaled (B n)) atTop (𝓝 0)) :
    RotationTest μ A := by
  intro n
  exact ((p n).mass.rotation_iff (p n).law).mp
    ((p n).mass.block_suffices (p n).law (hm n) (decay n))

end MMSMGaussianFinal
end
