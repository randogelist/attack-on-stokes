import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_HVR_Interval_Readout

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
The canonical actual RR coefficient receiver from BX24, parameterized
over every odd-zeta weight and every progression modulus.
-/
structure KGRHActualRRReceiver (k L : ℕ) where
  actualNormalizedRRCoeff : ℕ → ℂ
  strong_iff_subexponential :
    Nonempty (StrongKGRHSlice k L) ↔
      KGRHRRSubexponential actualNormalizedRRCoeff

/--
Explicit conditional admission of the [0,1]-HVR Fourier readout.

For every (k,L), it supplies:
* the AHVRPNT-to-actual-RR finite triangular intertwiner;
* the actual positive HVR interval measure and its Fourier readout;
* all-scale scaled-moment identities;
* the identification with the canonical BX24 RR coefficients.

This is an explicit CX input package, not an unconditional theorem.
-/
structure CX_KGRH_HVR_INTERVAL_READOUT where
  receiver : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    KGRHActualRRReceiver k L

  intertwiner : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    AHVRPNTKGRHRRIntertwiner k L

  hvrInterval : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    KGRHHVRIntervalHerglotzFamily k L (intertwiner k hk L hL)

  actualCoefficientIdentification :
    ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
      (intertwiner k hk L hL).rrCoeff =
        (receiver k hk L hL).actualNormalizedRRCoeff

/--
Conditional universal closure from the explicit interval-HVR admission.
The all-k/all-L quantifiers are retained.
-/
theorem CX_KGRH_HVR_INTERVAL_READOUT.implies_KGRHStrongAll
    (CX : CX_KGRH_HVR_INTERVAL_READOUT) :
    KGRHStrongAll := by
  intro k hk L hL
  let I : AHVRPNTKGRHRRIntertwiner k L :=
    CX.intertwiner k hk L hL
  have hgrowth : KGRHRRSubexponential I.rrCoeff :=
    (CX.hvrInterval k hk L hL).rrSubexponential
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
