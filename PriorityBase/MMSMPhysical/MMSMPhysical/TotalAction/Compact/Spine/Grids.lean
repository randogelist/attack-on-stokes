import MMSMPhysical.TotalAction.Compact.Spine.Lattice
import MMSMPhysical.TotalAction.Compact.Spine.Cube
import Mathlib.MeasureTheory.Group.Measure

/-! BX47. Both physical frequency measures give the geometry,
translation invariance, and angular triangle inequality required
by the same transport estimate. -/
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
namespace Fixed

theorem lattice_grid (d : ℕ) : (lattice d).Grid where
  cube := fun _ hs => lattice_cube d hs
  zero := by
    intro f
    refine Eventually.of_forall fun x hx => ?_
    by_cases h : x = 0
    · subst x
      exact lattice_zero f
    · exact ((lattice_pos x h).ne' hx).elim
  translate := fun x => measurePreserving_add_left (Measure.count : Measure (Mode d)) x
  triangle := lattice_triangle d
  radius := lattice_vector d

theorem continuum_grid (d : ℕ) : (continuum d).Grid where
  cube := fun _ hs => continuum_cube d hs
  zero := by
    intro f
    by_cases hd : d = 0
    · subst d
      refine Eventually.of_forall fun x _ => ?_
      exact PiLp.ext (fun j => Fin.elim0 j)
    · filter_upwards [continuum_pos d (Nat.pos_of_ne_zero hd)] with x hx
      exact fun he => (hx.ne' he).elim
  translate := continuum_translate d
  triangle := continuum_triangle d
  radius := continuum_vector d

theorem lattice_sfinite (d : ℕ) : SFinite (lattice d).σ := by
  change SFinite (Measure.count : Measure (Mode d))
  infer_instance

abbrev Product (i : MMSM.Case) := H i →ₗ[ℝ] H i →ₗ[ℝ] H i

/-- This statement contains no radius, level, window, or energy bound. -/
def Pairing : ∀ i : MMSM.Case, Product i → Prop
  | (d,.torus), B => (lattice d.val).TransportLaw B
  | (d,.wholeSpace), B => (continuum d.val).TransportLaw B

def Operators.packets {i : MMSM.Case} (o : Operators i) (h : Pairing i o.B) :
    Packets o.model i.1.val := by
  rcases i with ⟨d,r⟩
  cases r with
  | torus =>
    letI := lattice_sfinite d.val
    intro k hk
    exact (lattice_grid d.val).bounds (B := o.B) h hk
  | wholeSpace =>
    letI := continuum_sfinite d.val
    intro k hk
    exact (continuum_grid d.val).bounds (B := o.B) h hk

def Analysis.high (b : Analysis) (h : ∀ i : MMSM.Case, 3 ≤ i.1.val → Pairing i (b.ops i).B) :
    b.atlas.High := fun i hd => (b.ops i).packets (h i hd)

end Fixed
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
