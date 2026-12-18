import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.NativeHVR_Attachment

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/-- BX24 receiver for the canonical normalized KGRH RR coefficients. -/
structure KGRHActualRRReceiver (k L : ℕ) where
  actualNormalizedRRCoeff : ℕ → ℂ
  strong_iff_subexponential :
    Nonempty (StrongKGRHSlice k L) ↔
      KGRHRRSubexponential actualNormalizedRRCoeff

/--
Explicit conditional admission of the actual native HVR attachment.

For every odd-zeta weight and every progression modulus, this supplies:
* the AHVRPNT-to-actual-RR triangular intertwiner;
* the existing LanglandsAssembly HVRPositiveResolvent;
* its scale-dependent phase readout;
* the exact scaled-moment identity;
* identification with the canonical BX24 RR coefficients.

No fixed weight, fixed modulus, or cofinal restriction is made.
-/
structure CX_KGRH_NATIVE_HVR_ATTACHMENT where
  receiver : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    KGRHActualRRReceiver k L

  intertwiner : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    AHVRPNTKGRHRRIntertwiner k L

  nativeHVR : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    Nonempty (KGRHNativeHVRPhaseAttachment k L (intertwiner k hk L hL))

  actualCoefficientIdentification :
    ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
      (intertwiner k hk L hL).rrCoeff =
        (receiver k hk L hL).actualNormalizedRRCoeff

/--
Conditional universal closure from the native HVR attachment.
The proof is only the exact HVR moment bound, the coefficient
identification, and the existing BX24 growth equivalence.
-/
theorem CX_KGRH_NATIVE_HVR_ATTACHMENT.implies_KGRHStrongAll
    (CX : CX_KGRH_NATIVE_HVR_ATTACHMENT) :
    KGRHStrongAll := by
  intro k hk L hL
  let I : AHVRPNTKGRHRRIntertwiner k L :=
    CX.intertwiner k hk L hL
  obtain ⟨T⟩ := CX.nativeHVR k hk L hL
  have hgrowth : KGRHRRSubexponential I.rrCoeff :=
    T.rrSubexponential
  have hid :
      I.rrCoeff =
        (CX.receiver k hk L hL).actualNormalizedRRCoeff :=
    CX.actualCoefficientIdentification k hk L hL
  have hactual : KGRHRRSubexponential
      (CX.receiver k hk L hL).actualNormalizedRRCoeff := by
    rw [← hid]
    exact hgrowth
  exact ((CX.receiver k hk L hL).strong_iff_subexponential).2 hactual

end AttackOnZetaSeriousCandidateKGRH
