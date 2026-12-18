import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_HVR_Interval_Readout

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/-- BX24 receiver: canonical normalized RR growth is equivalent to KGRH. -/
structure KGRHActualRRReceiver (k L : ℕ) where
  actualNormalizedRRCoeff : ℕ → ℂ
  strong_iff_subexponential :
    Nonempty (StrongKGRHSlice k L) ↔
      KGRHRRSubexponential actualNormalizedRRCoeff

/--
Explicit conditional admission of the fixed-measure HVR transport.

For every (k,L), this admits:
* the AHVRPNT-to-actual-RR triangular intertwiner;
* one positive HVR source measure on [0,1];
* a scale-dependent measurable phase readout from that same measure;
* the exact scaled-moment identity at every 0<rho<1;
* identification with the canonical BX24 normalized RR coefficients.

This is a named CX bundle, not a global axiom or unconditional theorem.
-/
structure CX_KGRH_FIXED_HVR_TRANSPORT where
  receiver : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    KGRHActualRRReceiver k L

  intertwiner : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    AHVRPNTKGRHRRIntertwiner k L

  hvrTransport : ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
    ∃ T : KGRHFixedHVRPhaseTransport k L (intertwiner k hk L hL),
      T.HasExactRRReadout

  actualCoefficientIdentification :
    ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
      (intertwiner k hk L hL).rrCoeff =
        (receiver k hk L hL).actualNormalizedRRCoeff

/--
Conditional universal closure: fixed-measure HVR phase transport gives
the normalized RR growth estimate, which transfers to the canonical
KGRH RR coefficients and closes KGRH-STRONG by BX24.
-/
theorem CX_KGRH_FIXED_HVR_TRANSPORT.implies_KGRHStrongAll
    (CX : CX_KGRH_FIXED_HVR_TRANSPORT) :
    KGRHStrongAll := by
  intro k hk L hL
  let I : AHVRPNTKGRHRRIntertwiner k L :=
    CX.intertwiner k hk L hL
  obtain ⟨T, hT⟩ := CX.hvrTransport k hk L hL
  have hgrowth : KGRHRRSubexponential I.rrCoeff :=
    T.rrSubexponential hT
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
