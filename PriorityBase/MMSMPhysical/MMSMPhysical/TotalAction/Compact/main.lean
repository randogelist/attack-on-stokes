import MMSMPhysical.TotalAction.Compact.Spine.Construction

/-! MMSM TotalAction BX42–BX48. The compact theorem uses the analytic
charts alone. Only the higher-dimensional construction needs packets.
The probability statement is separated from the deterministic results. -/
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

variable {H : MMSM.Case → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℝ (H i)]

/-- (98). The dissipation function precedes the choice of terminal time. -/
theorem native_tested (b : Atlas H) (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (a : Data i) :
    ∃ A : ℝ → ℝ, ∀ T : ℝ, 0 < T → ENNReal.ofReal T < duration i ν a →
      Nonempty (Tested (H i) ν.val T (kinetic i ν a) A (chargeAt i ν a)) :=
  ⟨b.dissipation i ν a,fun _ ht hl => ⟨b.tested i ν a ht hl⟩⟩

/-- (111). Global lifetime is solely a premise on the datum. -/
theorem native_trace (b : Atlas H) (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (a : Data i) (hg : duration i ν a = ⊤) :
    OnRay ν.val (kinetic i ν a) (b.dissipation i ν a) (chargeAt i ν a) :=
  (b.path i ν a).onRay hg

/-- (112). A charge derivative without differentiating an unbounded
operator in the norm of the carrier. -/
theorem native_charge (b : Atlas H) (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (a : Data i) {T : ℝ} (ht : 0 < T) (hl : ENNReal.ofReal T < duration i ν a) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      |chargeAt i ν a s - chargeAt i ν a t| ≤ C * |s-t|) ∧
    ∀ r ∈ Ioo (0 : ℝ) T, HasDerivAt (chargeAt i ν a)
      (2 * ⟪(b.model i).spec.act (Weight.power (i.1.val-1)) (b.velocity i ν a r),
        (b.tested i ν a ht hl).F r⟫) r := by
  have w := b.path i ν a T ht hl
  exact ⟨w.charge_bound,fun _ hr => w.charge_deriv hr⟩

/-- (120). Neither Inputs nor any of its conclusions is a premise. -/
theorem main (b : Atlas H) (p : b.High) : Inputs H := b.inputs p

/-- The designated carrier has no free choice of Hilbert norm,
measure, spectral weights or masks. -/
theorem fixed_tested (a : Fixed.Analysis) (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (f : Data i) :
    ∃ A : ℝ → ℝ, ∀ T : ℝ, 0 < T → ENNReal.ofReal T < duration i ν f →
      Nonempty (Tested (Fixed.H i) ν.val T (kinetic i ν f) A (chargeAt i ν f)) :=
  native_tested a.atlas i ν f

theorem fixed_inputs (a : Fixed.Analysis) (p : a.atlas.High) : Inputs Fixed.H :=
  main a.atlas p

/-- In d ≥ 3 the Fourier pairing supplies the entire packet argument. -/
theorem inputs_of_pairing (a : Fixed.Analysis)
    (law : ∀ i : MMSM.Case, 3 ≤ i.1.val → Fixed.Pairing i (a.ops i).B) : Inputs Fixed.H :=
  fixed_inputs a (a.high law)

/-- The dissipation and velocity are prescribed functions of the
selected physical path. All active compact windows use the same pair. -/
theorem construction_tested (c : Fixed.Construction) (i : MMSM.Case)
    (ν : MMSM.RealViscosity) (a : Data i) {T : ℝ} (ht : 0 < T)
    (hl : ENNReal.ofReal T < duration i ν a) :
    ∃ x : Tested (Fixed.H i) ν.val T (kinetic i ν a) (Fixed.dissipation i ν a) (chargeAt i ν a),
      x.u = Fixed.pathVelocity i ν a ∧
      ∀ t ∈ Icc (0 : ℝ) T, x.u t = Fixed.nativeLift i ((pw.nativeFlows i ν).velocity a t) := by
  rw [← c.dissipation_eq i ν a]
  refine ⟨c.analysis.atlas.tested i ν a ht hl,c.velocity_eq i ν a,?_⟩
  intro t h
  change c.analysis.atlas.velocity i ν a t = _
  rw [c.velocity_eq]
  exact if_pos ⟨h.1,(ENNReal.ofReal_le_ofReal h.2).trans_lt hl⟩

theorem construction_inputs (c : Fixed.Construction) : Inputs Fixed.H :=
  fixed_inputs c.analysis c.high

theorem deterministic (b : Atlas H) (p : b.High) (i : MMSM.Case)
    (ν : MMSM.RealViscosity) :
    escaping i ν = ∅ ∧ (∀ a, J i ν a < ⊤ ↔ duration i ν a = ⊤) ∧
    finiteSet i ν = (pw.selected i ν).admitted ∧ MeasurableSet (finiteSet i ν) :=
  (main b p).family.deterministic i ν

theorem fixed_law (b : Atlas H) (p : b.High) :
    (CX01 ↔ ∀ i ν, selectedLaw i (finiteSet i ν) = 1) ∧
    ((∀ i ν, selectedLaw i (finiteSet i ν) = 1) ↔
      ∀ i ν, selectedLaw i {a | J i ν a = ⊤} = 0) :=
  MMSMPhysical.TotalAction.Realize.R05.main (main b p)

theorem under_quantum_exclusion (b : Atlas H) (p : b.High) (cx : CX01) :
    ∀ i : MMSM.Case, ∀ ν : MMSM.RealViscosity,
      selectedLaw i (finiteSet i ν) = 1 ∧ selectedLaw i {a | J i ν a = ⊤} = 0 :=
  MMSMPhysical.TotalAction.Realize.R05.under_quantum_exclusion (main b p) cx

theorem construction_deterministic (c : Fixed.Construction) (i : MMSM.Case)
    (ν : MMSM.RealViscosity) :
    escaping i ν = ∅ ∧ (∀ a, J i ν a < ⊤ ↔ duration i ν a = ⊤) ∧
    finiteSet i ν = (pw.selected i ν).admitted ∧ MeasurableSet (finiteSet i ν) :=
  deterministic c.analysis.atlas c.high i ν

theorem construction_under_quantum_exclusion (c : Fixed.Construction) (cx : CX01) :
    ∀ i : MMSM.Case, ∀ ν : MMSM.RealViscosity,
      selectedLaw i (finiteSet i ν) = 1 ∧ selectedLaw i {a | J i ν a = ⊤} = 0 :=
  under_quantum_exclusion c.analysis.atlas c.high cx

end MMSMPhysical.TotalAction.Realize.R05.Compact
end
