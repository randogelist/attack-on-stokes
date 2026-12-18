# PreLean plan — P-Admission_OZI_specialisation

Status: PREPARED SOURCE; NOT COMPILED; NOT SUBMITTED.  
Lake library: opt-in `PAdmissionOZI`; existing default target unchanged.

## 1. Locked target

The concrete target remains
[
\operatorname{AlgInd}_{\mathbb Q}
\{\zeta(2k+3):k\geq0\}.
]

The current source formalizes the conditional receiver over an abstract
`ObservableSystem`. The concrete instance using finite rational
multivariate polynomials evaluated at the odd zeta values is a separate
adapter obligation.

## 2. Prepared module layout

Lean module namespace: `PAdmissionOZI`.

```text
Irrationality-operator/
  PAdmissionOZI/
    main.lean
    AdmissionCheck.lean
    Spine/
      Interfaces.lean
      StrongToWeak.lean
      WeakToIrrational.lean
      TranscendenceReceiver.lean
      Capstone.lean
```

The human-readable research folder has hyphens and is not used as a Lean
module namespace. Its PreLean subfolder contains this documentation and
links to the sibling Lean source directory.

## 3. Formalized interfaces

`ObservableSystem` exposes:
- an observable carrier;
- real-valued evaluation;
- a nonconstant predicate;
- an explicit algebraicity predicate and zero-algebraic fact;
- the twisted logarithmic-derivative function.

`StrongKGRHCertificate` records a zero-free holomorphic-continuation
certificate and the resulting continuity of the continued logarithmic
derivative at (s=1).

`PNTAbelianProvider` exposes:
- eventual divisibility of factorials by each positive denominator;
- the fixed-modulus rational-phase Abelian limit (1).

`MinimalPolynomialComposition` exposes the classical algebra adapter:
an algebraic value of a nonconstant polynomial observable yields a
nonconstant rational-polynomial observable with value zero.

These are explicit interfaces. They are not hidden axioms and are not
yet instantiated by the concrete odd-zeta arithmetic objects.

## 4. Prepared proof modules

- `Interfaces.lean`: definitions of C, B, A0, A1 and OZI, plus explicit continuation/product/log-derivative matching fields.
- `ConcreteOddZeta.lean`: finite rational-polynomial carrier and evaluation at the real odd-zeta values; constants are separated from nonconstant observables.
- `KingsPrimeSeries.lean`: literal prime-progression exponential product and logarithmic-derivative series, plus the exact rational phase-collapse identity and untwisted series.
- `StrongToWeak.lean`: proves continuity at (1) implies
  ((\sigma-1)D(\sigma)\to0), then proves C → B.
- `WeakToIrrational.lean`: proves B → A0 using factorial
  divisibility and the PNT Abelian provider.
- `TranscendenceReceiver.lean`: proves A0 → A1 by minimal-polynomial
  composition and A1 ↔ OZI.
- `Capstone.lean`: assembles C → B → A0 → A1 → OZI.
- `AdmissionCheck.lean`: checks declarations and prints the capstone
  axiom list.

## 5. Remaining concrete adapters

1. **Concrete polynomial carrier:** instantiate `ObservableSystem`
   with finite `MvPolynomial` objects over (mathbb Q), evaluation
   at (zeta(3),zeta(5),ldots), and the correct nonconstant predicate.
2. **Minimal-polynomial composition:** prove the concrete
   `MinimalPolynomialComposition` theorem from the algebraic
   minimal-polynomial API.
3. **KINGS Dirichlet series:** define the actual prime sum and identify
   its logarithmic derivative with `twistedLogDerivative`.
4. **Strong continuation adapter:** construct
   `StrongKGRHCertificate` from the actual holomorphic zero-free
   continuation and prove continuity of its logarithmic derivative.
5. **PNT-AP adapter:** prove the rational-phase Abelian limit for the
   actual fixed-modulus prime sum and factorial cofinality.
6. **CX binding:** instantiate `StrongKGRHCofinal` with the exact
   polynomial KGRH cofinal conjecture as an explicit theorem argument.

The abstract receiver does not close these adapters. In particular,
the strong KGRH CX remains the principal mathematical frontier.

## 6. Build registration and execution boundary

The `PAdmissionOZI` library is registered in the existing
`Irrationality-operator/lakefile.toml` as an opt-in library. The
existing `defaultTargets = ["FamilyCertificate"]` is unchanged.

Source was prepared and read back from GitHub. No Lean/Lake execution,
local compilation, kernel audit, worker assignment, CI dispatch, or
evidence promotion was performed. A later compile requires explicit
authorization of the exact source revision, target and native E worker.
