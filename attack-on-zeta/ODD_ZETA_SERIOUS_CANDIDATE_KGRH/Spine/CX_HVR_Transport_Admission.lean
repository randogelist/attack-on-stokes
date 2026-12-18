import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_KGRH_RR_Herglotz

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
BX24 receiving criterion for the actual KGRH normalized RR coefficients.
The sequence is required to be the one obtained from the canonical
symmetric arithmetic RR and its conformal map.
-/
structure KGRHActualRRGrowthReceiver (k L : ℕ) where
  actualNormalizedRRCoeff : ℕ → ℂ
  strong_iff_growth :
    Nonempty (StrongKGRHSlice k L) ↔
      KGRHRRSubexponential actualNormalizedRRCoeff

/--
Explicit conditional admission of the missing universal HVR bridge.

For every k,L this supplies:
1. the AHVRPNT-to-actual-RR finite triangular intertwiner;
2. a positive HVR/Herglotz measure at every scale 0<rho<1;
3. the exact scaled-moment identity;
4. finite spectral mass at each scale;
5. identification with the canonical BX24 RR coefficients.

This is a named conditional input bundle, not a global axiom and not
a proof of the transport. The all-k/all-L quantifiers are retained.
-/
structure CX_KGRH_AHVRPNT_HVR_TRANSPORT where
  receiver : ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L → KGRHActualRRGrowthReceiver k L

  intertwiner : ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L → AHVRPNTKGRHRRIntertwiner k L

  hvrHerglotz : ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      KGRHAllScaleRRHerglotz k L (intertwiner k (by assumption) L (by assumption))

  actualCoefficientIdentification : ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      (intertwiner k (by assumption) L (by assumption)).rrCoeff =
        (receiver k (by assumption) L (by assumption)).actualNormalizedRRCoeff

/--
Conditional closure: the admitted HVR measures give the normalized RR
growth bound at every scale; the exact coefficient identification
transfers it to the canonical KGRH RR coefficients; BX24 then yields
KGRH-STRONG.

No RH, OZI/OZDI, or fixed-weight specialization is introduced.
-/
theorem CX_KGRH_AHVRPNT_HVR_TRANSPORT.implies_KGRHStrongAll
    (CX : CX_KGRH_AHVRPNT_HVR_TRANSPORT) :
    KGRHStrongAll := by
  intro k hk L hL
  let I : AHVRPNTKGRHRRIntertwiner k L :=
    CX.intertwiner k hk L hL
  have hscale : KGRHAllScaleRRHerglotz k L I :=
    CX.hvrHerglotz k hk L hL
  have hgrowth : KGRHRRSubexponential I.rrCoeff :=
    hscale.rrSubexponential
  have hid :
      I.rrCoeff =
        (CX.receiver k hk L hL).actualNormalizedRRCoeff :=
    CX.actualCoefficientIdentification k hk L hL
  have hactual : KGRHRRSubexponential
      (CX.receiver k hk L hL).actualNormalizedRRCoeff := by
    rw [← hid]
    exact hgrowth
  exact ((CX.receiver k hk L hL).strong_iff_growth).2 hactual

end AttackOnZetaSeriousCandidateKGRH
