import MMSMPhysical.TotalAction.Compact.Spine.Lifts
import MMSMPhysical.TotalAction.Compact.Spine.Transport

/-! BX42–44. The chart's lift is fixed. Physical tests read a scalar
Fourier integral, independently of which core-valued representative
is used for projected transport. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false
open BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ContDiff

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
open Native CXCore
open scoped ComplexConjugate
namespace Fixed

variable {d : ℕ}

def latticeTerm (f : Physical.Field d) (n : ℕ) (k : Mode d) : ℝ :=
  |(lattice d).ω k| ^ n * ‖torusRaw f k‖ ^ 2

/-- Only iterated Laplacians require a periodic Parseval calculation. -/
structure CellSlice (f : Physical.Field d) : Prop where
  zero : torusRaw f 0 = 0
  real : ∀ k j, Physical.coeff f (-k) j = conj (Physical.coeff f k j)
  perp : ∀ k, ∑ j, ((lattice d).κ k j : ℂ) * Physical.coeff f k j = 0
  series : ∀ m : ℕ, HasSum (latticeTerm f (4*m)) (Cell.energy m f)

variable {f : Physical.Field d}

theorem CellSlice.ok (h : CellSlice f) : TorusOK f := by
  refine ⟨h.zero,h.real,h.perp,fun n => ?_⟩
  have h0 : Summable (latticeTerm f 0) := (h.series 0).summable
  have hm := (h.series n).summable
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (abs_nonneg _) _)
    (sq_nonneg _)) ?_ (h0.add hm)
  intro k
  simp only [Pi.add_apply,latticeTerm,← add_mul,pow_zero]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rcases le_total |(lattice d).ω k| 1 with hle | hge
  · exact (pow_le_one₀ (abs_nonneg _) hle).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ hge (show n ≤ 4*n by omega)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem CellSlice.parseval (h : CellSlice f) (m : ℕ) :
    (lattice d).calculus.moment (4*m) (torusLift f) = Cell.energy m f := by
  have he : ∀ k, (torusLift f).val k = torusRaw f k :=
    fun k => PiLp.ext (torusLift_coeff f h.ok k)
  have hi : Integrable (latticeTerm f (4*m)) Measure.count :=
    integrable_count_iff.mpr (h.series m).summable.norm
  rw [(lattice d).moment]
  simp only [he]
  change (∫ k, latticeTerm f (4*m) k ∂Measure.count) = _
  rw [integral_countable hi]
  simpa only [count_real_singleton,one_smul] using (h.series m).tsum_eq

section SpatialTests
variable {i : MMSM.Case} {V P : Type} [AddCommGroup V] [Module ℝ V]

structure Tests (b : Transport i) (lift : V → H i) (good : V → Prop)
    (Δ N : V → V) (G : P → V) where
  vel : V → Prop
  pres : P → Prop
  raw : ∀ f, vel f → good f
  probe : H i → Probe V
  pair : ∀ φ ∈ b.test, ∀ f, vel f → (probe φ).read f = ⟪φ,lift f⟫
  lap : ∀ φ ∈ b.test, ∀ f, vel f → (probe φ).Reads (Δ f) ⟪φ,(spec i).lap (lift f)⟫
  adv : ∀ φ ∈ b.test, ∀ f, vel f → (probe φ).Reads (N f) (form i (lift f) (lift f) φ)
  grad : ∀ φ ∈ b.test, ∀ p, pres p → (probe φ).Reads (G p) 0

def Tests.chart {b : Transport i} {lift : V → H i} {good : V → Prop}
    {Δ N : V → V} {G : P → V} (t : Tests b lift good Δ N G) :
    Chart b.ops.model Δ N G where
  lift := lift
  vel := t.vel
  pres := t.pres
  probe := t.probe
  pair := t.pair
  lap := t.lap
  adv := by
    intro φ hφ v hv
    change (t.probe φ).Reads (N v) ⟪φ,b.B (lift v) (lift v)⟫
    rw [b.read]
    exact t.adv φ hφ v hv
  grad := t.grad

end SpatialTests
end Fixed
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
