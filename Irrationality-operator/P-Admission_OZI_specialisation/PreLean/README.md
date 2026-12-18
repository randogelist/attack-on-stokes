# PreLean source package

Status: PREPARED SOURCE; NOT COMPILED; NOT SUBMITTED.

The Lean module namespace is PAdmissionOZI. The human-readable research folder uses hyphens and therefore is not used as a Lean namespace. Source is kept in the sibling package directory Irrationality-operator/PAdmissionOZI; this avoids invalid module-name components while preserving the requested research-folder name.

## Source layout

- PAdmissionOZI/main.lean — opt-in root.
- PAdmissionOZI/Spine/Interfaces.lean — observable system, strong/weak admission, and explicit PNT/algebra interfaces.
- PAdmissionOZI/Spine/ConcreteOddZeta.lean — finite `MvPolynomial ℕ ℚ` carrier evaluated at the real parts of `riemannZeta (2k+3)`, with the real-axis identity recorded.
- PAdmissionOZI/Spine/AperyMomentState.lean — exact L-series moment identity and the ζ(3) base-mass anchor.
- PAdmissionOZI/Spine/KingsPrimeSeries.lean — literal factorial-progression KINGS product, logarithmic-derivative series, exact rational phase collapse, and explicit initial convergence adapter.
- PAdmissionOZI/Spine/StrongToWeak.lean — analyticity-to-Abelian-limit lemma and C₁ → B.
- PAdmissionOZI/Spine/WeakToIrrational.lean — B → A₀ via rational phase collapse and PNT provider.
- PAdmissionOZI/Spine/TranscendenceReceiver.lean — A₀ → A₁ → OZI.
- PAdmissionOZI/Spine/Capstone.lean — abstract conditional C₀ → C₁ → B → A₀ → A₁ → OZI receiver.
- PAdmissionOZI/Spine/ConcreteCapstone.lean — concrete odd-zeta conditional receiver.
- PAdmissionOZI/AdmissionCheck.lean — signatures and axiom audit.

## Explicit external interfaces

The source keeps the conjectural input and its classical adapters explicit:

1. StrongKGRHZeroFreeCofinal: the literal polynomial KGRH zero-free cofinal CX (C₀). Each continuation witness now also carries an `initialAnalytic` certificate for the actual KINGS prime series, preventing an unproved `tsum` fallback from serving as the initial function. StrongKGRHAnalyticUpgrade is now derived internally by `strongKGRHAnalyticUpgrade_of_initialIdentity` (C₁), not supplied as an external adapter. It transfers the initial product/logarithmic-derivative identity across the continuation equality using `Filter.EventuallyEq.deriv_eq`; StrongToWeak derives boundary analyticity and the Abelian limit.
2. PNTAbelianProvider: the fixed-modulus untwisted PNT-AP Abelian limit. Factorial divisibility cofinality is proved internally, and rational phase collapse is proved in KingsPrimeSeries.
3. KINGSInitialAnalyticAdapter: absolute convergence, holomorphy of the initial logarithmic series, and the termwise product/logarithmic-derivative identity.
4. MinimalPolynomialComposition: the classical algebra adapter that turns an algebraic observable value into a zero-valued nonconstant rational polynomial observable.

The initial-series, PNT-AP, and minimal-polynomial items are standard proof adapters, not additional CX inputs. The C₀ → C₁ bridge is now derived in source; compilation and kernel checking remain pending.

## Important limitation

The concrete finite-polynomial carrier, KINGS prime-series definitions, rational phase-collapse identity, and C₀ requirement for an initial KINGS analytic certificate are now installed. The unconditional local-uniform convergence and initial logarithmic-derivative argument is recorded in `../INITIAL_KINGS_ANALYTIC_DERIVATION.md`; its Lean proof remains pending. The KINGS initial analytic adapter explicitly isolates absolute summability, holomorphy of the logarithmic series, and the product logarithmic-derivative identity. These analytic facts, the continuation/zero-free adapter, the untwisted PNT-AP Abelian limit, and the concrete minimal-polynomial composition proof remain unproved.

No sorry, axiom, or hidden conjectural declaration is introduced by these modules. The CX and provider obligations are explicit theorem arguments / structures.

No local Lean or Lake execution has been performed.
