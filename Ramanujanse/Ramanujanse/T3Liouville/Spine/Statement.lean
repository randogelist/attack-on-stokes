import Ramanujanse.T3Liouville.Spine.Operator
import SingularClosure.GalerkinAlgebra

/-! The static operator on the real divergence-free spherical cutoff.
Logical n represents the physical cutoff n + 1. This module needs no
canonical trajectory, action integral, or XRegular theorem. -/

noncomputable section
set_option autoImplicit false
open SingularClosure
namespace T3Liouville

abbrev Axis := Frequency × Fin 3 × Bool

def readAxis (x : FourierCoeff) (i : Axis) : ℝ :=
  if i.2.2 then (x i.1 i.2.1).im else (x i.1 i.2.1).re

def fieldAxis (ν : ℝ) (n : ℕ) (x : FourierCoeff) (i : Axis) : ℝ :=
  if i.1 ∈ cutoffModes (n + 1) then readAxis (galerkinRhs ν (n + 1) x) i else 0

def phase (n : ℕ) (x : FourierCoeff) : Prop :=
  cutoffCoeff (n + 1) x = x ∧ SpectralReality x ∧ SpectralSolenoidal x

def native (ν : ℝ) : System FourierCoeff Axis where
  phase := phase
  read := readAxis
  field := fieldAxis ν
  energy := fun n => coefficientEnergy (n + 1)
  diss := fun n => coefficientDissipation (n + 1)

/-- The only conjectured operator bound. Positive viscosity is a binder
on the receiving theorems. There is no flow or PDE hypothesis in this definition. -/
def CX_LIOUVILLE (ν : ℝ) : Prop := (native ν).Estimate ν

variable {ν : ℝ}

/-- The normalized estimate includes the zero-seminorm case by rescaling. -/
theorem CX_LIOUVILLE_IFF_UNIT (hν : 0 < ν) :
    CX_LIOUVILLE ν ↔ (native ν).UnitEstimate ν :=
  (native ν).estimate_iff_unit hν

/-- If the estimate fails, a single radius witnesses unbounded evaluation
on normalized polynomials. Neither an optimizer nor a common test is needed. -/
theorem LIOUVILLE_COUNTERTEST (hν : 0 < ν) (h : ¬ CX_LIOUVILLE ν) :
    ∃ R : ℝ, 0 < R ∧ ∀ C : ℝ, ∃ (n : ℕ) (x : FourierCoeff) (p : Poly Axis),
      (native ν).ball1 n R x ∧ (native ν).UnitTest ν n R p ∧
        C < |p.eval (readAxis x)| := by
  classical
  by_contra hn
  apply h
  apply (CX_LIOUVILLE_IFF_UNIT hν).mpr
  intro R hR
  by_contra hnone
  apply hn
  refine ⟨R, hR, ?_⟩
  intro C
  by_contra hbad
  apply hnone
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro n x hx p hp
  apply le_of_not_gt
  intro he
  exact hbad ⟨n, x, p, hx, hp, (le_max_left C 0).trans_lt he⟩

end T3Liouville
end
