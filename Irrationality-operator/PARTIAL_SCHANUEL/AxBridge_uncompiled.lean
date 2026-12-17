import PARTIAL_SCHANUEL.Core_uncompiled

/-!
Ax bridge contract for PARTIAL_SCHANUEL.

The provider below is an explicit theorem obligation, not an axiom declaration.
Its mathematical discharge must construct the meromorphic differential field
on the common branch domain, identify its constant field with C, apply the
published one-derivation Ax theorem, and transfer the resulting finite
independent subfamily back to analytic germs.

No Ax theorem was found in the repository's existing FDSP₂ source or in the
searched Mathlib source index. The exact external theorem statement must be
authenticated before this provider is discharged.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.Frontdoor
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

/-- Ax's finite lower-bound output on the two analytic observation rows.

For a nonempty finite branch set I, the provider selects |I|+1 observations among
f_k and exp(f_k), algebraically independent over C as right-half-plane
germs. The proof obligation is the analytic differential-field realization
plus the one-derivation Ax theorem; it is not assumed as a global axiom. -/
structure AxFiniteObservationProvider
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hrho : 0 < rho) (hlambda : 0 < lambda) : Prop where
  finite_bound :
    ∀ I : Finset ℕ, I.Nonempty →
      ∃ J : Finset (Nat ⊕ Nat),
        J ⊆ branchSupport I ∧
        J.card = I.card + 1 ∧
        AlgebraicIndependent ℂ
          (fun j : J.attach =>
            branchObservationGerm b sigma c rho lambda hlambda j.1)

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end
