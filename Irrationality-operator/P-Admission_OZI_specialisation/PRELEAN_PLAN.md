# PreLean plan — P-Admission_OZI_specialisation

Status: PREPARED SOURCE; NOT COMPILED; NOT SUBMITTED.  
Lake library: opt-in `PAdmissionOZI`; existing default target unchanged.

## 1. Locked target

The concrete target is
[
\operatorname{AlgInd}_{\mathbb Q}
\{\zeta(2k+3):k\geq0\}.
]

The source now has a concrete finite-polynomial carrier evaluated at the
real odd-zeta values, a literal factorial-progression KINGS product and
logarithmic-derivative series, and a concrete conditional capstone.
The abstract interfaces remain visible so the CX and analytic providers
are explicit arguments rather than hidden axioms.

## 2. Prepared module layout

Lean module namespace: `PAdmissionOZI`.

```text
Irrationality-operator/
  PAdmissionOZI/
    main.lean
    AdmissionCheck.lean
    Spine/
      Interfaces.lean
      AperyMomentState.lean
      ConcreteOddZeta.lean
      KingsPrimeSeries.lean
      StrongToWeak.lean
      WeakToIrrational.lean
      TranscendenceReceiver.lean
      Capstone.lean
      ConcreteCapstone.lean
```

The human-readable research folder has hyphens and is not used as a Lean
module namespace. Its PreLean subfolder contains this documentation and
links to the sibling Lean source directory.

## 3. Formalized interfaces and concrete objects

`ObservableSystem` exposes:
- a finite-polynomial observable carrier and real-valued evaluation;
- a nonconstant predicate;
- an explicit algebraicity predicate and zero-algebraic fact;
- the actual twisted and untwisted logarithmic-derivative series;
- the rational phase-collapse identity.

`ConcreteOddZeta.lean` defines
`OddZetaPoly := MvPolynomial ℕ ℚ`, evaluation at the real parts of
`riemannZeta (2k+3)`, and the kernel-triviality formulation of OZI.
It records the standard real-axis fact for the odd-zeta values.

`KingsPrimeSeries.lean` defines the prime-progression phase, KINGS
exponential product, formal logarithmic-derivative series, and untwisted
series. It proves the exact rational phase collapse when the denominator
divides the progression modulus. It also exposes the initial convergence
and termwise logarithmic-derivative obligations as an explicit adapter.

`StrongKGRHContinuation` records the literal C₀ CX:
- an `initialAnalyticCertificate` for the actual KINGS product and logarithmic-derivative series at the selected modulus;
- a holomorphic continuation to `Re(s)>1/2`;
- zero-freeness on that half-plane;
- agreement with the actual KINGS product on `Re(s)>1`.

`StrongKGRHAnalyticUpgrade` is derived internally by `strongKGRHAnalyticUpgrade_of_initialIdentity` from C₀ and the initial product/logarithmic-derivative identity. It is not a second CX. The proof uses derivative equality on the open initial half-plane and analyticity of `-H'/H`. It
adds:
- the initial identity between the prime logarithmic-derivative series
  and the logarithmic derivative of the initial KINGS product;
- a continued logarithmic derivative equal to the continuation's
  logarithmic derivative;
- analyticity of that continued logarithmic derivative at (s=1);
- agreement with the initial Dirichlet series on the initial half-plane.

The concrete capstone now takes C₀ directly; C₁ is derived internally. Only C₀ is conjectural.

`PNTAbelianProvider` now requires only the fixed-modulus untwisted
PNT Abelian limit. Factorial divisibility cofinality is proved internally,
and rational phase collapse is proved by the KINGS phase lemma.

`MinimalPolynomialComposition` remains the explicit classical algebra
adapter: an algebraic value of a nonconstant polynomial observable yields
a nonconstant rational-polynomial observable with value zero.

## 4. Prepared proof modules

- `Interfaces.lean`: definitions of C, B, A0, A1 and OZI, plus exact
  product, continuation, phase-collapse and PNT interfaces.
- `ConcreteOddZeta.lean`: finite rational-polynomial carrier and
  evaluation at the real odd-zeta values.
- `AperyMomentState.lean`: exact L-series moment identity and the
  ζ(3) base-mass anchor. The full ℓ² spectral operator is not yet a
  formal dependency of the conditional receiver.
- `KingsPrimeSeries.lean`: literal KINGS product and Dirichlet series,
  rational phase collapse, untwisted series and initial analytic adapter.
- `StrongToWeak.lean`: analyticity at (1) implies vanishing normalized
  Abelian residue; proves C₁ → B.
- `WeakToIrrational.lean`: B → A0 using internal factorial cofinality,
  exact phase collapse and the untwisted PNT provider.
- `TranscendenceReceiver.lean`: proves A0 → A1 by minimal-polynomial
  composition and A1 ↔ OZI.
- `Capstone.lean`: assembles the abstract C₀ → C₁ → B → A0 → A1 → OZI chain.
- `ConcreteCapstone.lean`: specializes the receiver to the concrete
  odd-zeta polynomial carrier and actual KINGS series.
- `AdmissionCheck.lean`: checks declarations and prints the capstone
  axiom list.

## 5. Remaining concrete adapters

1. **Initial KINGS convergence:** the unconditional local-uniform majorant argument is derived in `INITIAL_KINGS_ANALYTIC_DERIVATION.md`; formalize its absolute/local uniform convergence and holomorphy on `Re(s)>1`.
2. **Termwise logarithmic derivative:** the chain-rule derivation of `-K'/K = D` is complete on paper in the same note; formalize the locally uniform derivative series and exact identity.
3. **Strong continuation adapter:** the C₀ → C₁ derivation is now prepared in Lean source using `EventuallyEq.deriv_eq`; check it on the pinned native worker. The paper derivation is in `C0_C1_ANALYTIC_UPGRADE.md`.
4. **Untwisted PNT adapter:** prove the normalized Abelian limit for the
   actual untwisted prime series at each fixed factorial modulus.
5. **Minimal-polynomial composition:** prove the concrete adapter for
   finite rational multivariate polynomials evaluated at the odd-zeta
   tuple.
6. **CX binding:** instantiate `StrongKGRHZeroFreeCofinal` with the exact
   polynomial KGRH zero-free cofinal conjecture, then apply the C₁
   analytic upgrade.

The abstract and concrete conditional receivers do not close these
analytic adapters. The strong polynomial KGRH cofinality remains the
principal mathematical frontier.

## 6. Build registration and execution boundary

The `PAdmissionOZI` library is registered in the existing
`Irrationality-operator/lakefile.toml` as an opt-in library. The
existing `defaultTargets = ["FamilyCertificate"]` is unchanged.

Source was prepared and read back from GitHub. No Lean/Lake execution,
local compilation, kernel audit, worker assignment, CI dispatch, or
evidence promotion was performed. A later compile requires explicit
authorization of the exact source revision, target and native E worker.
