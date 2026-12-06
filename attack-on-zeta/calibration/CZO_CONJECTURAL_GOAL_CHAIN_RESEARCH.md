# A conjectural closure chain for the actual all-odd goal

## 1. The goal and the unchanged anchor

The goal is the actual statement

\[
G:\qquad \forall k\ge 1,\quad \operatorname{Irrational}(\zeta(2k+1)).
\]

The existing anchor remains literally

\[
U=\texttt{CONJECTURE\_ZETA\_ODD}:
\quad \forall k\ge1\;\forall B\ge1\;\exists J,n,\qquad
B\,q_{k,J+1,n}\bigl(\rho_{k,J+1,n}-\rho_{k,J,n}\bigr)<1.
\]

Here \(\rho\) is the already fixed rational Euler--Hankel determinant root,
and \(q_{k,J+1,n}\) is its **advanced reduced denominator**. There is no
existential choice of a different approximation family. The constructed
uniform moment and variational theory supplies positivity and half
contraction internally, so the existing implication \(U\Rightarrow G\)
has no caller-supplied structural hypothesis.

The new source is **OddZetaConditional/ConjecturalClosureCore.lean**.
Its namespace is **AttackOnZeta.ConjecturalClosureCore**.

## 2. One precisely named missing bridge

Define the OPEN pointwise completeness conjecture

\[
\mathcal C_{\rm irr}:\quad
\forall k\ge1,\quad
\operatorname{Irrational}(\zeta(2k+1))
\Longrightarrow
\operatorname{AdjacentAdmission}(\rho_k).
\]

Its source name is **IrrationalityToCanonicalAdmission**.
The finite output demanded by this conjecture is explicit: for every
positive integer budget \(B\), it must return canonical indices \(J,n\)
satisfying the displayed denominator-weighted adjacent-gap inequality.
**canonical_check_of_irrationality** exposes exactly this output.

This is a reverse completeness conjecture about one arithmetic
construction. It is not a definition of irrationality and does not
replace the definition of **CONJECTURE_ZETA_ODD**.

The existing factorial endpoint gives a more operational formulation.
Let

\[
F_k:\quad
\forall N\in\mathbb N\;\exists r\ge N\;\forall z\in\mathbb Z,\qquad
\frac1{r+2}<\left|r!\,\zeta(2k+1)-z\right|.
\]

The existing theorem
**FactorialSeparation.irrational_iff_cofinalFactorialSeparation**
identifies \(F_k\) with irrationality. Consequently the following is an
exactly equivalent formulation of the OPEN bridge:

\[
\mathcal C_{\rm fac}:\quad
\forall k\ge1,\qquad F_k\Longrightarrow
\operatorname{AdjacentAdmission}(\rho_k).
\]

Its source name is **FactorialToCanonicalAdmission**; the theorem
**IRRATIONALITY_TO_CANONICAL_ADMISSION_IFF_FACTORIAL_TO_CANONICAL_ADMISSION**
proves \(\mathcal C_{\rm irr}\leftrightarrow\mathcal C_{\rm fac}\).
It proves equivalence of the two proposed assumptions, not either
assumption itself.

## 3. The successive chain

Write

\[
\gamma_{k,J,n}
=q_{k,J+1,n}(\rho_{k,J+1,n}-\rho_{k,J,n})>0,
\qquad
\sigma_{k,J,n}=\frac1{1+\gamma_{k,J,n}}.
\]

The following nodes keep the fixed canonical arithmetic data.

| Node | Exact content |
|---|---|
| \(G\) | Every actual odd zeta value is irrational. |
| \(F\) | \(\forall k\ge1,\ F_k\), the actual uniform factorial endpoint. |
| \(U\) | The unchanged canonical adjacent-admission anchor. |
| \(S\) | For every \(k,B\ge1\), some canonical score exceeds \(B/(B+1)\). |
| \(P\) | For every \(k,B\ge1\), some canonical GP ray score exceeds \(B/(B+1)\). |
| \(M\) | For every \(k\ge1\), the canonical slopes \(\gamma_{k,J,n}^{-1/2}\) are unbounded. |

Under the single displayed completeness premise, the arithmetic core is

\[
\boxed{G\ \longleftrightarrow\ F\
\mathrel{\overset{\mathcal C_{\rm fac}}{\longleftrightarrow}}\ U\
\longleftrightarrow\ S\
\longleftrightarrow\ P\
\longleftrightarrow\ M.}
\]

Every equivalence except the reverse \(F\Rightarrow U\) already follows
from the existing source theorems and constructed canonical structural
providers. The source theorem **CONJECTURAL_GOAL_CHAIN** returns these
successive equivalences as a conjunction, with
**hcomplete : IrrationalityToCanonicalAdmission** explicit.

The GP ray score is the existing rational function

\[
\operatorname{GP}_{\gamma}(t)
=1-(1-t)^2-\gamma t^2
=\frac1{1+\gamma}
 -(1+\gamma)\left(t-\frac1{1+\gamma}\right)^2.
\]

Thus its rational optimum is exactly \(\sigma\), attained at
\(t=\sigma\). This is an exact scalar GP attachment; it does not identify
the canonical zeta Hilbert model with a native NSE graph or a different
project's donor model. Such identifications require their own bridge.

The existing finite diagonal certificate characterization is also
attached:

\[
G\ \mathrel{\overset{\mathcal C_{\rm irr}}{\longleftrightarrow}}\
\forall N\ge1,\ \exists\text{ a finite batch for weights }1,\ldots,N
\text{ at budget }N.
\]

The theorem is **ALL_ODD_ZETA_IRRATIONAL_IFF_DIAGONAL_CERTIFICATES**.
The batch contains the actual canonical indices, and checking any supplied
finite batch is decidable.

## 4. What the open lifting must genuinely accomplish

Irrationality gives unrestricted small integer forms. The lifting must
instead control

\[
q_{\rm next}\delta
\quad\text{with}\quad
\delta=\rho_{\rm next}-\rho_{\rm previous},
\]

for the prescribed consecutive canonical roots. The denominator is the
advanced **reduced** denominator, and the gap bounds the advanced true
error from above. Neither unrestricted approximation nor positivity of
the Gram matrices supplies the required denominator savings.

This distinction cannot be erased by a generic approximation lemma.
For example, the irrational number
\(\alpha=\sum_{j\ge0}2^{-2^j}\) has partial sums \(r_J\) with positive,
half-contracting errors. Nevertheless

\[
q_{J+1}(r_{J+1}-r_J)=1
\]

for every \(J\); even budget \(1\) fails. This is not a counterexample to
the canonical odd-zeta completeness conjecture. It shows why its fixed
family is meaningful and why a proof needs special arithmetic structure.

The primitive-content and nonnested-denominator results in
**CZO_ARITHMETIC_IDENTIFICATION_RESEARCH.md** give concrete targets for
that structure. In reduced adjacent notation

\[
\rho_0=p_0/q_0,\quad \rho_1=p_1/q_1,\quad
\Delta=p_1q_0-p_0q_1>0,
\qquad
\gamma=\frac{\Delta}{q_0}.
\]

If \(q_0\mid q_1\), then \(\gamma\) is a positive integer. An actual
canonical-completeness proof must therefore produce sufficiently
efficient nonnested reduced denominators, not merely rational
approximants converging to the target.

## 5. A useful unconditional accounting identity

The new source also proves, without assuming completeness,

\[
U\quad\longleftrightarrow\quad
G\ \land\ \mathcal C_{\rm irr}.
\]

Its name is
**CONJECTURE_ZETA_ODD_IFF_GOAL_AND_CANONICAL_COMPLETENESS**.
The forward direction uses the already established irrationality
receiver and the canonical admission already supplied by \(U\).
The reverse direction applies the completeness hypothesis to each
irrational odd zeta value.

This identity is logical accounting of the missing content. It does not
establish \(G\), \(\mathcal C_{\rm irr}\), or \(U\) unconditionally.

## 6. Source scope and integration

The module reuses the actual declarations in:

- [OddZetaUniformStructuralClosure.lean](../OddZetaConditional/OddZetaUniformStructuralClosure.lean);
- [FactorialSeparation.lean](../OddZetaConditional/FactorialSeparation.lean);
- [ConjectureZetaOddConsequences.lean](../OddZetaConditional/ConjectureZetaOddConsequences.lean);
- [ConjectureZetaOddGPAttachment.lean](../OddZetaConditional/ConjectureZetaOddGPAttachment.lean);
- [ConjectureZetaOddCertificates.lean](../OddZetaConditional/ConjectureZetaOddCertificates.lean).

The factorial declaration was inspected directly at source revision
[53305836bc92a68b2f8bb0c1341a8a2545462ce8](https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/attack-on-zeta/OddZetaConditional/FactorialSeparation.lean).

It introduces no new axiom, imports no CZO axiom-input module, and leaves
the frozen anchor untouched. Each new OPEN conjecture is an ordinary
**Prop**; every theorem needing it has an explicit hypothesis.

The sibling project and spectral closure modules can extend this chain
through actual donor endpoints. Their extra transfers must remain named
premises, so a native RH, resolvent, or finite-spectral statement is not
silently treated as canonical arithmetic admission.

Status: static source preparation only. No local Lean/Lake/kernel
execution, hashing, publication, submission, or CI-state queries were
performed for this module. A native work check must match the exact
source revision; a successful work check would validate the conditional
proofs, not prove their OPEN completeness premise.
