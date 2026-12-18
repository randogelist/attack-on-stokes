# Generalized SOLOBOLO — conditional analytical closure

**Target:** GSO_CONDITIONAL_ANALYTICAL_CLOSURE  
**Package:** BKQRH_OZI / separate opt-in library GSOConditionalAnalyticalClosure  
**Toolchain:** Lean 4.33.0  
**Status:** source prepared; native Lean work check not yet observed.  
**Mode:** soft conditional closure. No unconditional OZDI claim.

## Adjusted spine

Classical RH
  -> Cofinal QQRH                         [existing source equivalence]
  -> RH/cofinal slope input
Finite arithmetic source package           [existing selected inputs]
  -> Generalized SOLOBOLO                  [explicit conditional interface]
       - GP/AHVR polarized moment kernels agree
       - transported spectral response equals the P-functional
  -> RH_GSO_SPECTRAL_ANNIHILATION          [open analytical obligation]
  -> P-functional FunctionalAnnihilation   [derived by pairing transport]
  -> OZDI.Statement                        [existing structural receiver]

## Lean interface

Framework/GSOConditionalClosure.lean introduces GeneralizedSOLOBOLO with
two deliberately separate interfaces:

1. moment_intertwining: equality of all polarized GP/AHVR moment-kernel
   entries;
2. spectralResponse_eq_PFunctional: transport of the AHVR response to
   the numerical P-functional.

The second identity is not inferred from moment equality by notation or
analogy. It is an explicit P-coherence obligation.

The module is isolated from the canonical FDSN_OZDI_TRANSFER_PreLean admission target. It is an optional adapter and does not expand that target's dependency closure.

The module defines RHGSO_SpectralAnnihilation G as the remaining
RH/cofinal-QQRH implication that every numerical polynomial relation has
zero AHVR spectral response.

From that input, Lean derives:

- functionalAnnihilation_of_GSO_spectralAnnihilation;
- ozdi_of_GSO_RH_cofinalQQRH;
- ozdi_of_GSO_and_RH, using the existing cofinalQQRH_from_RH theorem.

The OZDI step uses the existing ozdi_iff_functionalAnnihilation structural
receiver. No prime-row independence assumption is introduced into this
parent route.

## Exact conditional theorem

  ozdi_of_GSO_and_RH
    (G : GeneralizedSOLOBOLO)
    (hSpectral : RHGSO_SpectralAnnihilation G)
    (I : Inputs) :
    OZDI.Statement

The theorem is conditional on the supplied GSO instance and hSpectral.
These are ordinary theorem arguments, not new Lean axioms.

## What this module does not claim

- It does not construct the positive-contraction Hilbert-space realization
  or prove cyclic completeness.
- It does not derive the GP/AHVR moment intertwiner.
- It does not derive the P-functional pairing identity.
- It does not derive RH-dependent spectral annihilation.
- It does not prove unconditional OZDI.

The first three are the mathematical construction obligations for a genuine
Generalized SOLOBOLO instance. The last is the principal open analytical
bridge. The conditional receiver itself is a source-level Lean theorem and
must still pass the authorized native worker build and subsequent kernel
audit before any formal verification claim.
