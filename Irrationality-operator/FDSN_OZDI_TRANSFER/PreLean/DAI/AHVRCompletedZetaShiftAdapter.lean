import FDSN_OZDI_TRANSFER.PreLean.DAI.AHVRFiniteShiftBlockReceiver

/-!
# Completed-zeta adapter for the ordinary PFA shift receiver

The principal AHVR CharacterWitness controls the completed xi logarithmic
derivative. Ordinary zeta derivatives are obtained only after applying
the explicit archimedean completion factor. This module keeps those two
pieces separate and exposes the exact finite Leibniz adapter contract.

The provider record is a receiver interface on Re w > 1. The concrete
instantiation and the principal Poisson input are in AHVRPrincipalXiJets.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open CX01OZDI
open scoped BigOperators

/-- Derivatives of the explicit archimedean factor multiplying xi to
recover ordinary zeta. -/
structure PrincipalCompletedZetaJetProvider where
  xiJet : ℂ → ℕ → ℂ
  archJet : ℂ → ℕ → ℂ
  ordinaryJet : ℂ → ℕ → ℂ
  leibniz : ∀ (w : ℂ) (m : ℕ), 1 < w.re →
    ordinaryJet w m =
      ∑ r ∈ Finset.range (m + 1),
        (Nat.choose m r : ℂ) * archJet w (m-r) * xiJet w r
  ordinary_eq_riemannZeta : ∀ (w : ℂ) (m : ℕ),
    ordinaryJet w m = iteratedDeriv m riemannZeta w

/-- The completed-zeta contribution to one ordinary shifted derivative
coordinate, with the archimedean factor kept explicit. -/
def completedZetaShiftJet
    (J : PrincipalCompletedZetaJetProvider) (i : Index) (a : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (i.2 + 1),
    (Nat.choose i.2 r : ℂ) *
      J.archJet (2 * (i.1 : ℂ) + 2 * (a : ℂ) + 3) (i.2-r) *
      J.xiJet (2 * (i.1 : ℂ) + 2 * (a : ℂ) + 3) r

theorem pfaShiftJet_eq_completedZetaShiftJet
    (J : PrincipalCompletedZetaJetProvider) (i : Index) (a : ℕ) :
    pfaShiftJet i a = completedZetaShiftJet J i a := by
  unfold pfaShiftJet completedZetaShiftJet
  rw [← J.ordinary_eq_riemannZeta]
  apply J.leibniz
  have hi : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  norm_num [Complex.add_re, Complex.mul_re]
  <;> linarith

/-- The P-gradient's ordinary PFA shift response decomposes into the
finite completed-xi jet contribution supplied by the provider. -/
theorem pfaShiftResponse_eq_completedZetaJet
    (J : PrincipalCompletedZetaJetProvider) (P : Poly) (a : ℕ) :
    pfaShiftResponse P a =
      ∑ i ∈ P.vars, gradient P i *
        completedZetaShiftJet J i a := by
  unfold pfaShiftResponse
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : ℂ => gradient P i * z)
    (pfaShiftJet_eq_completedZetaShiftJet J i a)

/-- The support-restricted PFA shift response is the same completed-xi
finite jet pairing, on an explicitly selected support block. -/
def completedZetaShiftBlockResponse
    (J : PrincipalCompletedZetaJetProvider)
    (I : Finset Index) (P : Poly) (a : ℕ) : ℂ :=
  ∑ i ∈ I, gradient P i * completedZetaShiftJet J i a

theorem pfaShiftBlockResponse_eq_completedZetaShiftBlockResponse
    (J : PrincipalCompletedZetaJetProvider)
    (I : Finset Index) (P : Poly) (a : ℕ) :
    pfaShiftBlockResponse I P a =
      completedZetaShiftBlockResponse J I P a := by
  unfold pfaShiftBlockResponse completedZetaShiftBlockResponse
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : ℂ => gradient P i * z)
    (pfaShiftJet_eq_completedZetaShiftJet J i a)

/-- The support-specific finite detector now consumes the actual
completed-zeta shift block once its provider identity is instantiated. -/
theorem gradient_zero_of_completed_zeta_shift_block
    (J : PrincipalCompletedZetaJetProvider)
    (P : Poly) (I : Finset Index)
    (D : PFAFiniteShiftDetector I)
    (hBlock : ∀ a ∈ D.shifts,
      completedZetaShiftBlockResponse J I P a = 0) :
    ∀ i ∈ I, gradient P i = 0 := by
  apply gradient_zero_of_finite_pfa_shift_block P I D
  intro a ha
  rw [pfaShiftBlockResponse_eq_completedZetaShiftBlockResponse J I P a]
  exact hBlock a ha

#check PrincipalCompletedZetaJetProvider
#check completedZetaShiftJet
#check pfaShiftResponse_eq_completedZetaJet
#check gradient_zero_of_completed_zeta_shift_block

#print axioms pfaShiftResponse_eq_completedZetaJet
#print axioms gradient_zero_of_completed_zeta_shift_block

end FDSNOZDITransfer.PreLean.DAI
