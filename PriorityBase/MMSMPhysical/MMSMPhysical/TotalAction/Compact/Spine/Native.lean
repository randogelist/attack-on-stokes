import MMSMPhysical.TotalAction.Compact.Spine.Torus
import MMSMPhysical.TotalAction.Compact.Spine.Whole
import MMSMPhysical.TotalAction.Transport.main

/-! Native assembly. No globally surviving data are postulated. -/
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

section Restrict

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def activePart (τ : ℝ≥0∞) (u : ℝ → V) (t : ℝ) : V :=
  if 0 ≤ t ∧ ENNReal.ofReal t < τ then u t else 0

theorem PathOn.restrict {D : Model V} {d : ℕ} {ν : ℝ} {τ : ℝ≥0∞}
    {u : ℝ → V} {e R : ℝ → ℝ} (p : PathOn D d ν τ u e R) :
    PathOn D d ν τ (activePart τ u) e R := by
  intro T ht hl
  have x := p T ht hl
  have he (t : ℝ) (h : t ∈ Icc (0 : ℝ) T) : activePart τ u t = u t :=
    if_pos ⟨h.1,(ENNReal.ofReal_le_ofReal h.2).trans_lt hl⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t h
    rw [he t h,x.mass t h]
  · intro t h
    rw [he t h,x.charge t h]
  · intro m
    obtain ⟨C,hC,hw⟩ := x.bounds m
    refine ⟨C,hC,fun t h => ?_⟩
    rw [he t h]
    exact hw t h
  · intro φ hφ
    exact (x.cont φ hφ).congr (fun t h => by simp only [he t h])
  · intro φ hφ t h
    rw [he t (Ioo_subset_Icc_self h)]
    apply (x.law φ hφ t h).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
    simp only [he s (Ioo_subset_Icc_self hs)]

end Restrict

/-- Spatial analysis indexed by the physical space, without a law,
viscosity, datum, observation time, action or lifetime parameter. -/
structure Atlas (H : MMSM.Case → Type) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] where
  model : ∀ i, Model (H i)
  torus : ∀ i : MMSM.Case, Cell.Analysis i.1.val (model (i.1,.torus))
  whole : ∀ i : MMSM.Case, Euclid.Analysis i.1.val (model (i.1,.wholeSpace))

variable {H : MMSM.Case → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℝ (H i)]

namespace Atlas

variable (b : Atlas H)

def lift : ∀ i : MMSM.Case, SpaceField i → H i
  | (d,.torus) => (b.torus (d,.torus)).chart.lift
  | (d,.wholeSpace) => (b.whole (d,.wholeSpace)).chart.lift

variable (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i)

def velocity : ℝ → H i :=
  activePart (duration i ν a) (fun t => b.lift i ((pw.nativeFlows i ν).velocity a t))

def dissipation : ℝ → ℝ := (b.model i).diss (b.velocity i ν a)

theorem path : PathOn (b.model i) i.1.val ν.val (duration i ν a)
    (b.velocity i ν a) (kinetic i ν a) (chargeAt i ν a) := by
  unfold velocity
  apply PathOn.restrict
  rcases i with ⟨d,o⟩
  cases o with
  | torus => exact Cell.path (d,.torus) ν a (b.torus (d,.torus))
  | wholeSpace => exact Euclid.path (d,.wholeSpace) ν a (b.whole (d,.wholeSpace))

def tested {T : ℝ} (ht : 0 < T) (hl : ENNReal.ofReal T < duration i ν a) :
    Tested (H i) ν.val T (kinetic i ν a) (b.dissipation i ν a) (chargeAt i ν a) :=
  (b.path i ν a T ht hl).tested

theorem agrees {T t : ℝ} (ht : 0 < T) (hl : ENNReal.ofReal T < duration i ν a)
    (h : t ∈ Icc (0 : ℝ) T) :
    (b.tested i ν a ht hl).u t = b.lift i ((pw.nativeFlows i ν).velocity a t) := by
  change b.velocity i ν a t = _
  unfold velocity activePart
  exact if_pos ⟨h.1,(ENNReal.ofReal_le_ofReal h.2).trans_lt hl⟩

theorem two (hd : i.1.val = 2) (hg : duration i ν a = ⊤) :
    TwoWindows (H i) ν.val (kinetic i ν a) (b.dissipation i ν a) (chargeAt i ν a) :=
  (b.path i ν a).two hg hd

theorem higher (hd : 3 ≤ i.1.val) (hg : duration i ν a = ⊤)
    (p : Packets (b.model i) i.1.val) :
    StrongWindows (H i) i.1.val ν.val (kinetic i ν a)
      (b.dissipation i ν a) (chargeAt i ν a) :=
  (b.path i ν a).strong hg hd ν.property p

def High := ∀ j : MMSM.Case, 3 ≤ j.1.val → Packets (b.model j) j.1.val

theorem inputs (p : b.High) : Inputs H where
  two := fun j hd v f hg => ⟨b.dissipation j v f,b.two j v f hd hg⟩
  higher := fun j hd v f hg => ⟨b.dissipation j v f,(b.higher j v f hd hg (p j hd)).forget⟩

end Atlas
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
