# PreLean source package

Status: PREPARED SOURCE; NOT COMPILED; NOT SUBMITTED.

The Lean module namespace is PAdmissionOZI. The human-readable research folder uses hyphens and therefore is not used as a Lean namespace. Source is kept in the sibling package directory Irrationality-operator/PAdmissionOZI; this avoids invalid module-name components while preserving the requested research-folder name.

## Source layout

- PAdmissionOZI/main.lean — opt-in root.
- PAdmissionOZI/Spine/Interfaces.lean — observable system, strong/weak admission, and explicit PNT/algebra interfaces.
- PAdmissionOZI/Spine/StrongToWeak.lean — continuity-to-Abelian-limit lemma and C → B.
- PAdmissionOZI/Spine/WeakToIrrational.lean — B → A₀ via rational phase collapse and PNT provider.
- PAdmissionOZI/Spine/TranscendenceReceiver.lean — A₀ → A₁ → OZI.
- PAdmissionOZI/Spine/Capstone.lean — conditional C → B → A₀ → A₁ → OZI receiver.
- PAdmissionOZI/AdmissionCheck.lean — signatures and axiom audit.

## Explicit external interfaces

The source keeps three inputs visible:

1. StrongKGRHCofinal: the polynomial KGRH cofinal CX. Each certificate now explicitly carries a continuation function, differentiability on Re(s)>1/2, nonvanishing there, agreement of its logarithmic derivative with the initial Dirichlet-series logarithmic derivative on Re(s)>1, and continuity at s=1.
2. PNTAbelianProvider: the exact fixed-modulus PNT-AP Abelian limit for rational phases, plus factorial divisibility cofinality.
3. MinimalPolynomialComposition: the classical algebra adapter that turns an algebraic observable value into a zero-valued nonconstant rational polynomial observable.

The third item is not a new conjecture. It is an implementation obligation for the concrete finite-polynomial carrier. The second is a classical analytic provider interface, but the actual prime-series/PNT adapter has not yet been implemented.

## Important limitation

ObservableSystem.twistedLogDerivative is an abstract interface. This source proves the conditional receiver once supplied with the exact analytic provider; it does not yet define the prime sum in Lean or prove the PNT-AP Abelian limit for that sum. Likewise, the concrete MvPolynomial instance evaluating at riemannZeta (2k+3) is not yet installed.

No sorry, axiom, or hidden conjectural declaration is introduced by these modules. The CX and provider obligations are explicit theorem arguments / structures.

No local Lean or Lake execution has been performed.
