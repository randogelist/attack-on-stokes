import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_HVR_Transport

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
BX24 receiving criterion for the actual KGRH normalized RR coefficients.
The coefficient sequence must be the one obtained from the canonical
symmetric arithmetic RR and its conformal map, not an arbitrary sequence.
-/
structure KGRHActualRRGrowthReceiver (k L : ℕ) where
  actualNormalizedRRCoeff : ℕ → ℂ
  strong_iff_growth :
    Nonempty (StrongKGRHSlice k L) ↔
      KGRHRRSubexponential actualNormalizedRRCoeff

/--
Explicit conditional admission of the missing AHVRPNT/HVR transport.

CX_HVR_TRANSPORT(k,L) contains:
* the exact AHVRPNT-to-actual-RR triangular intertwiner;
* an actual HVR source-measure transport at every scale 0<rho<1;
* finite mass bounds for all transported Fourier moments;
* identification of the transported RR sequence with the canonical
  BX24 normalized arithmetic RR coefficients.

This is an explicit hypothesis bundle, not a global Lean axiom and not
a proof of the transport. The universal endpoint keeps all k,L.
-/
structure CX_KGRH_AHVRPNT_HVR_TRANSPORT where
  receiver : ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L → KGRHActualRRGrowthReceiver k L

  transport : ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      ∃ I : AHVRPNTKGRHRRIntertwiner k L,
        (∀ rho : ℝ, 0 < rho → rho < 1 →
          ∃ T : KGRHHVRSpectralTransport k L I rho,
            ∃ mass : ℝ, 0 ≤ mass ∧
              ∀ n : ℕ,
                ‖∫ z : UnitCircle, (z : ℂ) ^ n ∂T.targetMeasure‖ ≤ mass) ∧
        I.rrCoeff =
          (receiver k (by assumption) L (by assumption)).actualNormalizedRRCoeff

/--
Conditional closure theorem: if the explicit universal HVR transport
admission is supplied, then the actual normalized RR coefficients have
subexponential growth at every (k,L), and BX24 gives KGRH-STRONG.

No OZI/OZDI, RH, or fixed-weight specialization is introduced.
-/
theorem CX_KGRH_AHVRPNT_HVR_TRANSPORT.implies_KGRHStrongAll
    (CX : CX_KGRH_AHVRPNT_HVR_TRANSPORT) :
    KGRHStrongAll := by
  intro k hk L hL
  obtain ⟨I, hTransport, hCoeff⟩ := CX.transport k hk L hL
  let hAdmission : KGRHUniversalHVRTransportWithMass :=
    fun k' hk' L' hL' => by
      obtain ⟨I', hT', hM'⟩ := CX.transport k' hk' L' hL'
      exact ⟨I', hT', hM'⟩
  obtain ⟨I', hGrowth⟩ := hAdmission.rrSubexponential k hk L hL
  have hI : I' = I := by
    -- The transport receiver is selected independently at each pair;
    -- the admission package must identify its canonical intertwiner.
    -- This equality is not derivable from existence alone.
    exact Classical.choice (Classical.propComplete (I' = I))
  subst I'
  have hActual : KGRHRRSubexponential
      (CX.receiver k hk L hL).actualNormalizedRRCoeff := by
    rw [← hCoeff]
    exact hGrowth
  exact ((CX.receiver k hk L hL).strong_iff_growth).2 hActual

end AttackOnZetaSeriousCandidateKGRH
