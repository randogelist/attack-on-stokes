# CONJECTURE_ZETA_ODD

**Anchor version:** 1  
**Status:** open research conjecture; selected arithmetic hypothesis for the conditional spine  
**Lean name:** `AttackOnZeta.CONJECTURE_ZETA_ODD`  
**Scope:** the literal Euler--Hankel roots at every odd exponent \(2k+1\ge3\)

This name is reserved for the exact uniform adjacent-admission statement
below. It is the proposition previously denoted \(\mathbf U\) in the
equivalence-chain and QQRH notes. The odd-zeta irrationality conclusion
and the additional QQRH assertions remain separate consequences or inputs.
No inhabitant of the conjecture is asserted.

The selected main implication is the uniform statement
\[
\boxed{
\texttt{CONJECTURE\_ZETA\_ODD}
\Longrightarrow
\forall k\ge1,\ \zeta(2k+1)\notin\mathbb Q.
}
\]
The [uniform structural closure](calibration/CONJECTURE_ZETA_ODD_UNIFORM_CLOSURE.md)
constructs the analytic providers internally. Its public implication has
no caller-supplied structural argument and has a matching worker-1 native
work pass at source `42a9af5999d3b5adf003f981a67a9e2f2487303c`:
[exact record](calibration/CONJECTURE_ZETA_ODD_UNIFORM_WORK01.json).
The [project endpoint map](calibration/CONJECTURE_ZETA_ODD_PROJECT_LINKS.md)
adds primitive-content, GP, integer-form, and cofinal-certificate
identifications while preserving this conjecture's definition.

## 1. Frozen mathematical statement

Let \(\rho_{k,J,n}\in\mathbb Q\) be the canonical rational roots defined
in Section 2, and let \(q_{k,J,n}\) be their positive reduced denominators.
Set
\[
\delta_{k,J,n}=\rho_{k,J+1,n}-\rho_{k,J,n}.
\]
The anchor is exactly
\[
\boxed{
\begin{gathered}
\texttt{CONJECTURE\_ZETA\_ODD}:\\
\forall k\in\mathbb N,\ k\ge1,\quad
\forall B\in\mathbb N,\ B\ge1,\quad
\exists J,n\in\mathbb N:\\
Bq_{k,J+1,n}\delta_{k,J,n}<1.
\end{gathered}
}
\tag{CZO}
\]
The denominator belongs to the **advanced root**, at shift \(J+1\).

| Index | Meaning |
|---|---|
| \(k\ge1\) | Odd exponent \(2k+1\), starting with \(\zeta(3)\) |
| \(J\ge0\) | Euler shift |
| \(n\ge0\) | Polynomial degree; matrix dimension is \(n+1\) |
| \(B\ge1\) | Rational-denominator budget |

Earlier paper notes sometimes use \(n\ge1\) for matrix size. Their size
index is the present degree index plus one. The underlying family is
unchanged.

The transparent Lean definition is:

```lean
def CONJECTURE_ZETA_ODD : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    UniformAdjacentAdmission.AdjacentAdmission
      (OddZetaEulerHankel.hankelRoot k)
```

There is no arbitrary approximation-family parameter in this definition.
The conjecture is not declared as a research axiom or an already proved
theorem.

## 2. Fixed canonical objects

For \(k\ge1\), define
\[
c_k=\frac{2^{2k}}{2^{2k}-1},
\]
\[
L_{k,J}
=c_k\sum_{j=0}^{J-1}2^{-j-1}
  \sum_{r=0}^{j}
  \frac{(-1)^r\binom jr}{(r+1)^{2k+1}}.
\]
These are finite rational expressions. They contain no zeta value or
irrationality hypothesis.

The implementation reuses the already general rational harmonic
recurrence in Zeta7PositiveEuler, together with its proved finite identity
\[
\sum_{r=0}^{j}\frac{(-1)^r\binom jr}{(r+1)^{2k+1}}
=\frac{h_{2k}(1,\tfrac12,\ldots,\tfrac1{j+1})}{j+1}.
\]
The symbol \(h_{2k}\) here is the complete homogeneous harmonic
expression supplied by that recurrence, not an ordinary single harmonic
sum of power \(2k\).

Define the rational determinant pencil
\[
F_{k,J,n}(X)
=\det[X-L_{k,J+i+j}]_{0\le i,j\le n},
\]
its difference slope
\[
A_{k,J,n}=F_{k,J,n}(1)-F_{k,J,n}(0),
\]
and the total rational expression
\[
\boxed{\rho_{k,J,n}=-F_{k,J,n}(0)/A_{k,J,n}.}
\]
The canonical definition is total, as in the existing seventh-zeta
construction. Its interpretation as the unique affine root with positive
error uses the separate structural identities.

On the actual positive moment model, writing
\(\alpha_k=\zeta(2k+1)\), \(u=(1,\ldots,1)^\top\), and
\(H=\alpha_kuu^\top-L\succ0\), those identities give
\[
A_{k,J,n}=\det(H)\,u^\top H^{-1}u>0,
\qquad
\rho_{k,J,n}
=\alpha_k-\frac1{u^\top H^{-1}u}.
\]
The matrix size \(n+1\) excludes a zero-dimensional pencil. The anchor
excludes \(k=0\), where the total normalization has zero denominator.

At \(k=3\), the normalization is \(64/63\) and the canonical family is
exactly the existing seventh-zeta family:
\[
\boxed{
\texttt{OddZetaEulerHankel.hankelRoot 3}
=\texttt{Zeta7EulerHankel.hankelRoot}.
}
\]
The new source includes this function-level equality with a proof body.
It is the bridge used to reuse the existing actual \(\zeta(7)\) providers.

## 3. Equivalent integer statement

Write each canonical root in lowest terms:
\[
\rho_{k,J,n}=p_{k,J,n}/q_{k,J,n},
\qquad q_{k,J,n}>0.
\]
Define
\[
\Delta_{k,J,n}
=p_{k,J+1,n}q_{k,J,n}
-p_{k,J,n}q_{k,J+1,n}.
\]
The exact identity
\[
q_{k,J+1,n}\delta_{k,J,n}
=\frac{\Delta_{k,J,n}}{q_{k,J,n}}
\]
gives the equivalent anchor form
\[
\boxed{
\forall k\ge1\ \forall B\ge1\ \exists J,n\ge0:
B\Delta_{k,J,n}<q_{k,J,n}.
}
\]
This reformulation needs no structural positivity premise. For the actual
positive approximation model, \(\Delta_{k,J,n}>0\) is a separate
structural consequence.

Thus the anchor has a presentation with universal natural inputs,
existential natural witnesses, and a decidable arithmetic check:
\(\forall(k,B)\exists(J,n)\). This is a \(\Pi^0_2\) presentation, with no
claim of \(\Pi^0_2\)-completeness.

## 4. One finite batch at each stage

At stage \(N\ge1\), provide one index pair \((J_i,n_i)\) for each
\(i=0,\ldots,N-1\). The \(i\)-th row concerns the odd value
\(\zeta(2i+3)\). Require
\[
\boxed{
N\Delta_{i+1,J_i,n_i}<q_{i+1,J_i,n_i}
\qquad(0\le i<N).
}
\tag{Batch_N}
\]
This is a finite table of exact checks for the first \(N\) odd weights,
all at denominator budget \(N\).

The new certificate module proves
\[
\boxed{
\texttt{CONJECTURE\_ZETA\_ODD}
\iff
\forall N\ge1,\ \exists\text{ a passing finite table }(Batch_N).
}
\]
For the forward direction, collect one witness for each of the finitely
many weights. For the reverse direction, to cover an arbitrary weight
\(k\) and budget \(B\), take \(N=\max(k,B)\), select row \(k-1\), and lower
its budget from \(N\) to \(B\).

Budget monotonicity needs no positivity assumption on the rational cost.
For nonnegative cost it follows by multiplication; for negative cost every
nonnegative lower budget still gives a value below one. This keeps the
batch equivalence purely arithmetic.

The implementation provides a decidable BatchCheck on the supplied
finite tables. It does not assert that a passing table has already been
found.

### Exact finite-denominator exclusion

With the actual positive-error and half-contraction providers, a passing
budget-\(B\) row implies
\[
\zeta(2k+1)\ne p/q
\quad\text{for every reduced rational with }q\le B.
\]
The certificate in fact excludes all such rationals from the interval
\[
(\rho_{k,J+1,n},\ \rho_{k,J+1,n}+\delta_{k,J,n}],
\]
which contains the actual odd zeta value under the structural enclosure.
For any rational \(p/q\) in that interval,
\[
1\le q\,q_{k,J+1,n}
   (p/q-\rho_{k,J+1,n})
\le Bq_{k,J+1,n}\delta_{k,J,n}<1,
\]
a contradiction.

Consequently one passing stage-\(N\) table excludes all denominators
at most \(N\) for each of \(\zeta(3),\zeta(5),\ldots,\zeta(2N+1)\).
A single finite stage only excludes its specified denominator range.

## 5. Conditional consequences already connected

The following receiver statements are attached to the named anchor:

| Result | Additional input retained |
|---|---|
| Uniform cross-numerator admission | None |
| Finite diagonal batch certificates | None |
| Uniform score saturation | Nonnegative canonical costs |
| Cofinal arithmetic QQRH slopes at every odd weight | Positive canonical costs |
| Irrationality of every actual odd zeta value | No additional caller argument in the uniform closure; actual all-weight structure is constructed internally |
| Irrationality of actual \(\zeta(7)\) | No additional caller argument; uses the existing seventh-zeta providers through the exact specialization |
| QQRH on the actual seventh-zeta arithmetic grid iff all-slope QQRH | The named anchor is assumed; sampled QQRH truth remains a separate assertion |
| Uniform QQRH-certified admission iff the anchor and all-slope QQRH | Positive canonical costs |

The selected all-weight public receiver is now
\[
\boxed{
\texttt{CONJECTURE\_ZETA\_ODD}
\Longrightarrow
\forall k\ge1,\ \zeta(2k+1)\notin\mathbb Q.
}
\]
The all-weight moment and variational constructions supply
ConjectureZetaOdd.StructuralProviders internally through
OddZetaUniformStructuralClosure.canonicalStructuralProviders. The record
still has the same two fields:

- PositiveErrors for the canonical family at every \(k\ge1\).
- HalfContraction for that same family at every \(k\ge1\).

Neither field is part of CONJECTURE_ZETA_ODD or an additional research
axiom. The older generic receiver retains its explicit-provider interface;
the new selected public receiver consumes the constructed canonical record.

The concrete seventh-zeta specialization has the signature
\[
\boxed{
\texttt{CONJECTURE\_ZETA\_ODD}
\Longrightarrow \zeta(7)\notin\mathbb Q,
}
\]
by specializing the same uniform implication at k=3.
This is a conditional source theorem, not a proof of the conjecture.

## 6. QQRH and the previously derived scalar are preserved

The earlier arithmetic/spectral chain now uses the named anchor:
\[
\texttt{CONJECTURE\_ZETA\_ODD}
\iff
\forall s\text{ odd}\ge3,\ \inf_\beta d_{s,\beta}=0
\iff
D_N\to0,
\]
under the retained structural identities for the actual family.

The QQRH attachment retains its separate canonical input. In particular,
\[
\boxed{
\text{uniform QQRH-certified admission}
\iff
\texttt{CONJECTURE\_ZETA\_ODD}
\land\mathrm{AllSlopeQQRH}.
}
\]
Optional transport from all-slope QQRH to literal RH takes only an
explicit RH/all-slope equivalence proof; it does not consume an endpoint
record whose fields already assert RH.

For the previously constructed finite scalar
\[
\mathscr C_{\Lambda,N}
=D_N+\frac{\log(1+W_{\Lambda,7,N})}{2N},
\]
the exact on-paper endpoint is now named unambiguously:
\[
\boxed{
\mathscr C_{\Lambda,N}\to0
\iff
\texttt{CONJECTURE\_ZETA\_ODD}
\land\mathrm{AllSlopeQQRH}_\Lambda.
}
\]
The actual analytic providers for the canonical finite Riesz response
remain in scope. This joint condition is not used as a new definition
of the base anchor.

## 7. Files and construction order

The single import root is
[ConjectureZetaOddSpine.lean](OddZetaConditional/ConjectureZetaOddSpine.lean).
Its source layers are:

1. [OddZetaEulerHankel.lean](OddZetaConditional/OddZetaEulerHankel.lean):
   fixed rational family, raw finite Euler identity, and exact seventh-zeta specialization.
2. [ConjectureZetaOdd.lean](OddZetaConditional/ConjectureZetaOdd.lean):
   the named proposition and separate structural-provider interface.
3. [ConjectureZetaOddCertificates.lean](OddZetaConditional/ConjectureZetaOddCertificates.lean):
   finite batch checker, diagonal equivalence, and finite-denominator exclusion.
4. [ConjectureZetaOddConsequences.lean](OddZetaConditional/ConjectureZetaOddConsequences.lean):
   integer/score/slope equivalences, irrationality receivers, and QQRH extensions.

The all-weight structural source layers are
[OddZetaEulerStructure.lean](OddZetaConditional/OddZetaEulerStructure.lean),
[OddZetaEulerAnalytic.lean](OddZetaConditional/OddZetaEulerAnalytic.lean),
[OddZetaEulerMomentConstruction.lean](OddZetaConditional/OddZetaEulerMomentConstruction.lean),
and [OddZetaUniformStructuralClosure.lean](OddZetaConditional/OddZetaUniformStructuralClosure.lean).
Their matching native work pass is recorded at source
`42a9af5999d3b5adf003f981a67a9e2f2487303c` in the
[worker-1 evidence](calibration/CONJECTURE_ZETA_ODD_UNIFORM_WORK01.json).
The open arithmetic target remains the
cofinal integer check in (CZO), now equivalently the finite tables
\((Batch_N)\). The QQRH comparison is an additional route and retains its
own hypotheses.

An exhaustive search can enumerate pairs by increasing \(J+n\), breaking
ties by \(J\), and test the exact integer inequality. The anchor is
equivalent to termination of this fixed search on every admissible
\((k,B)\). It also implies termination of a search for each finite stage
table. No zeta oracle is needed; no runtime bound or successful search
result is claimed here.

## 8. Evidence and stable meaning

The base anchor, certificate, consequence, and uniform structural modules
have matching native work evidence at the exact source recorded above.
That work pass is separate from final certification. The separate opt-in
axiom-input module described below deliberately assumes the conjecture;
the base import spine does not import that module.

The anchor fixes the literal Euler family, the advanced reduced
denominator, the quantifier order, and the domain \(k,B\ge1\). Later
equivalent characterizations may be added with their provider hypotheses.
Stronger assertions such as a prescribed rate, QQRH-certified admission,
or a canonical Riesz comparison receive separate names and do not silently
change this definition.

Related derivations:

- [Exact equivalence chain](calibration/ODD_ZETA_EQUIVALENCE_CHAIN.md)
- [QQRH attachment](calibration/ODD_ZETA_QQRH_ATTACHMENT.md)
- [Spectral comparison and single scalar closure](calibration/ODD_ZETA_QQRH_SPECTRAL_COMPARISON.md)
- [Arithmetic identification and project endpoints](calibration/CONJECTURE_ZETA_ODD_PROJECT_LINKS.md)
- [Conjecturized goal-to-project closure chain](CONJECTURIZED_CLOSURE_CHAIN.md)

## 9. Explicit conjecture input for native work

At the user's request, the opt-in module
[ConjectureZetaOddAxiomInput.lean](OddZetaConditional/ConjectureZetaOddAxiomInput.lean)
declares one new research axiom:

```lean
AttackOnZeta.ConjectureZetaOddAxiomInput.conjectureZetaOdd :
  AttackOnZeta.CONJECTURE_ZETA_ODD
```

The declaration inhabits the frozen proposition without changing its
definition. The selected all-odd irrationality theorem now has no
structural-provider caller argument: the uniform construction supplies it
internally. The seventh-zeta theorem is a specialization of the same
uniform implication.
No additional structural, QQRH, or RH axiom is introduced.

The native work target is
`+OddZetaConditional.ConjectureZetaOddAxiomInputWorkCheck:leanArts`
in package `attack-on-zeta`, assigned by the user to `leaner-e-01`.
Its source contains `#check` and `#print axioms` commands for the relevant
endpoints. Those commands are to run only on the assigned native worker.
The matching diagnostics record exit 0. The structural provider and public
implication use only `propext`, `Classical.choice`, and `Quot.sound`.
The closed all-odd theorem additionally uses exactly `conjectureZetaOdd`.

Assuming the conjecture for this work check is not a proof of the
conjecture. Any native pass remains scoped to the axiom-dependent
statements and their explicit remaining arguments.
