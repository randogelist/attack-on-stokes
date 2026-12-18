import Mathlib.NumberTheory.LSeries.RiemannZeta
import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter

/-!
# Finite positive-shift receiver for the PFA / zeta-jet channel

This is deliberately separate from the von-Mangoldt PNT-DAI moment
provider. The PFA shift responses are ordinary zeta-derivative values.
The AHVR prime-power moments are von-Mangoldt-weighted logarithmic
moments and are not identified with these values.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open CX01OZDI
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open scoped BigOperators

/-- The ordinary arithmetic shift of the zeta-jet coordinate (k,m). -/
def pfaShiftJet (i : Index) (a : ℕ) : ℂ :=
  iteratedDeriv i.2 riemannZeta (2 * (i.1 : ℂ) + 2 * (a : ℂ) + 3)

/-- The finite P-gradient response on the polynomial's ordinary
zeta-jet shift orbit. -/
def pfaShiftResponse (P : Poly) (a : ℕ) : ℂ :=
  ∑ i ∈ P.vars, gradient P i * pfaShiftJet i a

/-- A support-restricted shift response, allowing the finite detector
to use an explicit coordinate block I. -/
def pfaShiftBlockResponse (I : Finset Index) (P : Poly) (a : ℕ) : ℂ :=
  ∑ i ∈ I, gradient P i * pfaShiftJet i a

/-- The finite shift response is its explicit finite gradient pairing
with the ordinary shifted zeta-jet vector. -/
theorem pfaShiftResponse_eq_finite_gradient_pairing
    (P : Poly) (a : ℕ) :
    pfaShiftResponse P a =
      ∑ i ∈ P.vars, gradient P i * pfaShiftJet i a := by
  rfl

/-- A support-specific finite shift detector. The separates field states
that the selected ordinary zeta-jet shift vectors span the finite
coordinate space, expressed in its dual annihilator form. Its arithmetic
proof is supplied by shift-tail totality, not by Mangoldt moments. -/
structure PFAFiniteShiftDetector (I : Finset Index) where
  shifts : Finset ℕ
  shifts_positive : ∀ a ∈ shifts, 1 ≤ a
  separates : ∀ g : Index → ℂ,
    (∀ a ∈ shifts,
      (∑ i ∈ I, g i * pfaShiftJet i a) = 0) →
    ∀ i ∈ I, g i = 0

/-- For a fixed finite coordinate block, vanishing of the P-functional
on a finite separating shift block forces the gradient to vanish on I. -/
theorem gradient_zero_of_finite_pfa_shift_block
    (P : Poly) (I : Finset Index)
    (D : PFAFiniteShiftDetector I)
    (hBlock : ∀ a ∈ D.shifts, pfaShiftBlockResponse I P a = 0) :
    ∀ i ∈ I, gradient P i = 0 := by
  apply D.separates (gradient P)
  intro a ha
  exact hBlock a ha

/-- The finite shift detector only addresses the ordinary PFA channel.
No equality with the von-Mangoldt-weighted pGradientMomentCombination
is asserted here. -/
#check pfaShiftJet
#check pfaShiftResponse
#check pfaShiftBlockResponse
#check PFAFiniteShiftDetector
#check gradient_zero_of_finite_pfa_shift_block

#print axioms gradient_zero_of_finite_pfa_shift_block

end FDSNOZDITransfer.PreLean.DAI
