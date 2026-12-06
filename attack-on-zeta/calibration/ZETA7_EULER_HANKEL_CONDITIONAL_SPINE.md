# Euler–Hankel spine towards irrationality of zeta(7)

Date: 6 December 2026  
Stage: native conditional work pass; AX01 and AX02 constructed; two inputs remain on the original route  
Package: attack-on-zeta  
Mathematical target: Irrational (AttackOnZeta.oddZeta 3)

## 1. Conditional endpoint

The parameterized receiver is:

    AttackOnZeta.Zeta7EulerHankel.ZETA7_EULER_HANKEL_CONDITIONAL_IRRATIONALITY
      (M : EulerMomentModel)
      (D : MomentToDeterminantBridge)
      (C : MomentToChebyshevBridge)
      (A : DenominatorAdmission) :
      Irrational (oddZeta 3)

The optional research-axiom wrapper is:

    AttackOnZeta.Zeta7EulerHankel.Research.
      ZETA7_EULER_HANKEL_CONDITIONAL_FORMAL_CLOSURE :
      Irrational (oddZeta 3)

The wrapper admits exactly the four named project inputs listed below.
Its premise-free surface type does not make its conclusion unconditional.
The ordinary receiver exposes all four hypotheses and does not import the
research-axiom module.

The underlying structural theorem and its complete on-paper proof remain
in [the foundation packet](ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION.md).
The conditional assembly passed the assigned native E07 work check at source
c08b6e118703d4e277dc288fb4943522ee69621e. A subsequent native construction
supplies AX01 at source 65f83f2b6275fc8a0b161105ca616c990ec054b1. The original-route
receiver at that stage took D, C and A. The subsequent [AX02 construction](ZETA7_EULER_VARIATIONAL_CONSTRUCTION.md)
supplies D as well. The current original receiver takes C and A; the adjacent
receiver takes only its distinct AdjacentAdmission arithmetic input.

## 2. Concrete shared data

The actual target and rational Euler input are fixed:

$$
\alpha=\zeta(7)=\mathrm{oddZeta}(3),\qquad
L_J=(64/63)\,\mathrm{positiveEulerPartial}(J)\in\mathbb Q.
$$

For every J,m in Nat, define the rational pencil and its total rational root:

$$
\Phi_{J,m}(X)=\det[X-L_{J+i+j}]_{0\le i,j\le m},
\qquad s_{J,m}=\Phi_{J,m}(1)-\Phi_{J,m}(0),
$$
$$
\rho_{J,m}=-\Phi_{J,m}(0)/s_{J,m}.
$$

The D bridge separately proves positive slope. Rational division is total in
Lean, so the definition alone would not establish that the root is valid.

The positive integer Chebyshev normalization is constructed without natural
subtraction. Define

$$
(C_0,S_0)=(1,0),\qquad
(C_{m+1},S_{m+1})=(3C_m+4S_m,\ 2C_m+3S_m).
$$

Then \((3+2\sqrt2)^m=C_m+S_m\sqrt2\), so \(C_m=T_m(3)\).
The source supplies proof bodies for \(C_m>0\), the two initial values, and
the subtraction-free recurrence

$$
C_{m+2}+C_m=6C_{m+1}.
$$

The polynomial trial construction still belongs to the open C bridge.

Set

$$
N_{J,m}=63\,2^J C_m^2,\qquad
U_{J,m}=\frac{64}{N_{J,m}},\qquad
q_{J,m}=\mathrm{den}(\rho_{J,m})>0.
$$

The finite checker uses only the actual rational determinant roots and
integer arithmetic:

$$
\mathrm{HankelCheck}(B,J,m):
\quad 64Bq_{J,m}<N_{J,m}.
$$

Both a proposition and a Bool checker are defined. No irrationality predicate
or unknown real value occurs in this arithmetic test.

## 3. Input contracts and current status

| Input | Exact role | Nature of remaining work |
| --- | --- | --- |
| AX01 / M | Actual Euler moment integrals and strictly positive shifted Gram quadratic forms | Constructed and natively checked in Zeta7EulerMomentConstruction |
| AX02 / D | M implies affine determinant, positive slope, positive root error and attained variational minimum | Constructed and natively checked in Zeta7EulerVariationalConstruction |
| AX03 / C | M implies normalized polynomial trial vectors with \(C_m^2\)-scaled energy at most \(\alpha-L_J\) | Chebyshev polynomial construction and estimate |
| AX04 / A | For every \(B\ge1\), produce J,m with \(64Bq_{J,m}<N_{J,m}\) | Genuine open arithmetic admission |

The original capstone retains four explicit input contracts, and its historical
four-axiom wrapper remains unchanged. AX01 and AX02 now have constructed
native-checked witnesses; the current original-route receiver supplies both
and exposes C and A. AX03 retains its paper derivation and open formal construction.
AX04 has not been derived and may fail for this particular approximation family
even if zeta(7) is irrational. It is sufficient, not an asserted equivalence.

### AX01: actual moment model

The formal coordinates are the existing source's t>0 variables:

$$
y(t)=\frac{1-e^{-t}}2,\qquad
w(t)=\frac{t^6e^{-t}}{720},\qquad
K(t)=\frac{64}{63}\frac{w(t)}{1+e^{-t}}.
$$

The model uses the fixed measure volume restricted to \(t>0\), not an
unspecified existential spectral measure. It states integrability and

$$
E_J:=\alpha-L_J=\int_0^\infty K(t)y(t)^J\,dt.
$$

For \(H_{J,m}=[E_{J+i+j}]\) and a real coefficient vector a, it also states
integrability and the exact quadratic readout

$$
a^T H_{J,m}a
=\int_0^\infty K(t)y(t)^J
  \left(\sum_{i=0}^m a_i y(t)^i\right)^2\,dt,
$$

together with strict positivity for every nonzero vector.
The public existing Euler integral identities are the intended donors.
The inequality-only enclosure by itself does not identify this model.

### AX02: determinant and variational bridge

The contract is an implication from M to the following facts for the same
defined pencil and root:

$$
\Phi_{J,m}(X)=\Phi_{J,m}(0)+s_{J,m}X,\qquad s_{J,m}>0,
$$
$$
0<\alpha-\rho_{J,m}
=\min_{\sum_i a_i=1}a^T H_{J,m}a.
$$

The Lean structure records both the lower-bound property for every normalized
vector and an attained normalized vector. This is an exact minimum contract.
The source proves the root equation from the affine identity and positive
slope; it does not choose an independent replacement approximation sequence.

### AX03: Chebyshev trial bridge

The contract produces a normalized real coefficient vector a for every J,m:

$$
\sum_i a_i=1,\qquad
C_m^2\,a^TH_{J,m}a\le E_J.
$$

The intended polynomial is \(T_m(4y-1)/T_m(3)\). This input is phrased using
the actual Gram quadratic form and actual Euler error.

The receiver then combines AX02's universal minimum inequality with this
trial vector to prove

$$
C_m^2(\alpha-\rho_{J,m})\le E_J.
$$

The already established Euler enclosure supplies

$$
63\,2^J E_J\le64.
$$

Multiplying proves

$$
0<\alpha-\rho_{J,m}\le\frac{64}{63\,2^J C_m^2}.
$$

This composition and the exact reuse of the Euler bound have proof bodies
in the source; they are not extra research axioms.

### AX04: cofinal reduced-denominator admission

$$
\boxed{
\forall B\in\mathbb N,\ 1\le B,\quad
\exists J,m\in\mathbb N:\ 64Bq_{J,m}<63\,2^J C_m^2.
}
$$

The quantifier ranges over every possible proposed rational denominator.
A single successful bound or infinitely many tests for one fixed B do not
supply this input. No additional cofinality in J or m is needed once this
exact denominator-by-denominator statement is available.

## 4. Proof of the receiving implication

Assume \(\alpha=A/B\), with \(A\in\mathbb Z\) and \(B\ge1\).
Apply AX04 at B and write the chosen rational root as \(\rho=p/q\) in
lowest terms.

Strict positivity gives a positive integer

$$
Aq-Bp=Bq(\alpha-\rho)>0.
$$

Consequently \(Bq(\alpha-\rho)\ge1\). The approximation bound and integer test
instead give

$$
Bq(\alpha-\rho)
\le \frac{64Bq}{N_{J,m}}<1,
$$

a contradiction.

The generic source proves the denominator-clearing identity for two arbitrary
rationals, the positive integer floor, the exclusion lemma, the exact conversion
between the real envelope budget and integer inequality, and the final
irrationality receiver. These are ordinary proofs with arguments.

## 5. Dependency spine

~~~mermaid
flowchart TD
    E["Existing Euler enclosure"] --> P["Positive root error bound"]
    M["Constructed moment model"] --> D["Constructed determinant minimum"]
    M --> C["Open Chebyshev trial"]
    D --> P
    C --> P
    P --> F["Finite rational exclusion"]
    A["Open denominator admission"] --> F
    F --> I["Conditional irrationality of zeta(7)"]
~~~

The generic rational-separation edge also feeds finite exclusion. It is
implemented independently of the three analytic/algebraic bridge inputs.

## 6. Source map and exact targets

| File | Purpose |
| --- | --- |
| [PositiveRationalApproximation.lean](../OddZetaConditional/PositiveRationalApproximation.lean) | Generic proved receiving argument; no new research axioms |
| [Zeta7EulerHankel.lean](../OddZetaConditional/Zeta7EulerHankel.lean) | Concrete data, bridge contracts, structural composition, finite soundness, explicit-argument closure |
| [Zeta7EulerHankelAxioms.lean](../OddZetaConditional/Zeta7EulerHankelAxioms.lean) | Optional four-axiom assembly, explicitly conditional |
| [Zeta7EulerHankelWorkCheck.lean](../OddZetaConditional/Zeta7EulerHankelWorkCheck.lean) | Natively checked exported signatures and axiom dependencies |

The checked package is attack-on-zeta, with existing Lean 4.33.0 and
Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

Independent generic edge target:

    +OddZetaConditional.PositiveRationalApproximation:leanArts

Parameterized spine target:

    +OddZetaConditional.Zeta7EulerHankel:leanArts

Full conditional source and dependency-report target:

    +OddZetaConditional.Zeta7EulerHankelWorkCheck:leanArts

The parameterized core does not import the optional research-axiom module.
The observed native work pass is bound to the published source commit above,
the full work-check target, and the assigned native E07 worker.

The native dependency reports show only propext, Classical.choice and
Quot.sound for the generic irrationality receiver and the parameterized
capstone. Its four hypotheses remain visible in its type. The optional
wrapper reports those standard axioms plus exactly AX01–AX04; compiling its
axiom declarations does not construct proofs of the four inputs.

## 7. Evidence and next obligation

The assigned native E07 build finished successfully for the exact published
source. All four new modules were actually compiled, including the final
signature and dependency-report target.

| Binding | Observed value |
| --- | --- |
| Source commit | c08b6e118703d4e277dc288fb4943522ee69621e |
| Request | zeta7-euler-hankel-c08b6e11-e07-r1 |
| Worker | leaner-e-07 / Leaner-07 / slot 07 |
| Target | +OddZetaConditional.Zeta7EulerHankelWorkCheck:leanArts |
| Native result | FINISHED, build phase, exit 0 |
| Workflow run / attempt / job | 47667713309 / 1 / 146139468429 |
| Finished UTC | 2026-12-06T15:35:37.258465+00:00 |

The [native job](https://github.com/randogelist/test/actions/runs/47667713309/job/146139468429),
[immutable request ledger](ZETA7_EULER_HANKEL_NATIVE_REQUESTS.json) and
[matching native evidence](ZETA7_EULER_HANKEL_NATIVE_WORK_PASS.json) preserve
the exact binding, freshly compiled module names, terminal receipt, and
three theorem-level dependency reports.

The initial native pass above established the four-input conditional composition
and its reported dependencies. The later [identity work check](ZETA7_EULER_IDENTITY_STRENGTHENING.json)
constructs AX01 and checks the new three-input and adjacent two-input receivers.
Final certification, database admission, a published theorem binary, and
unconditional irrationality of zeta(7) are not established by these work checks.

The [AX02 construction](ZETA7_EULER_VARIATIONAL_CONSTRUCTION.md) now supplies the actual determinant and
attained variational minimum from the constructed positive moment model.
Its native work pass checks the unconditional adjacent enclosure, finite
exclusion and one-input arithmetic receiver. AX03 remains the next formal
bridge for the original Chebyshev route. The adjacent-root route
uses the support contraction instead and needs no separate AX03. Its arithmetic
admission is a different sufficient condition, not an asserted consequence of
the original denominator admission.

The separate existing Euler factorial/carry equivalence remains available
as another arithmetic route. This packet preserves the selected
reduced-denominator admission and does not silently replace it with a
different certificate. The adjacent-root receiver is documented as an explicit
additional route in the strengthening packet.


The current native binding and six dependency reports are recorded in [ZETA7_EULER_VARIATIONAL_CONSTRUCTION.json](ZETA7_EULER_VARIATIONAL_CONSTRUCTION.json). The original route retains two inputs; the adjacent route retains one.
