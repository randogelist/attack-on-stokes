import MMSMPhysical.LocalNative.Deterministic.Spine.Output
import MMSMPhysical.LocalNative.Deterministic.Spine.Linear

/-! All five r7 comparison fields for the SAME graph, tensor, clock and decoder. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}
variable {S : Model i M} {P : ProductFacts M}

theorem comparison (hd : 2 ≤ d) (c : CoreLaw S) (a₀ : InitialFacts S)
    (r : SliceFacts S P ν) (D : PathFacts P ν) (out : Output S P ν) (N : Tensor M) :
    Comparison ((spatial hd c a₀ r).order (linearEstimates M ν) N S.bound) where
  forward := by
    intro a u p H sol _ s ε hs he hl
    exact forward_path hd c r N sol hs he hl
  regular := by
    intro a s b seed δ hδ x _ hx
    have h := full_slab hd c a₀ r D N seed hδ x hx
    exact ⟨h.1,h.2.1⟩
  differentiate := by
    intro a s b seed δ hδ x _ hx _
    exact (full_slab hd c a₀ r D N seed hδ x hx).2.2
  inverse := by
    intro y hy
    change M.canRaise y ∧ M.raise y ∈ M.smoothCore at hy
    exact S.read_inverse c hy.1 hy.2
  synthesize := by
    intro s T hs hT z hz he
    have h : SmoothSlab M s T z := hz
    refine Piece.replace (out s T hs hT z h he) ?_ ?_
    · intro t ht
      exact congrArg Prod.fst (S.read_lower (h.1 t (tail_mem ht)))
    · intro t ht
      exact congrArg Prod.snd (S.read_lower (h.1 t (tail_mem ht)))

def slabFacts (hd : 2 ≤ d) (c : CoreLaw S) (a₀ : InitialFacts S)
    (r : SliceFacts S P ν) (D : PathFacts P ν) (out : Output S P ν) (N : Tensor M) :
    SlabFacts i ν M S.lift S.bound N where
  linear := linearEstimates M ν
  spatial := spatial hd c a₀ r
  comparison := comparison hd c a₀ r D out N

end MMSMPhysical.LocalNative.Deterministic
end
