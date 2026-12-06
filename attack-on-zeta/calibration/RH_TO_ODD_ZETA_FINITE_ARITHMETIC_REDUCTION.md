# RH to uniform odd-zeta irrationality: finite-arithmetic reduction

Date: 6 December 2026  
Branch: main  
Target: B-Tier  
Status: prepared reduction; the extraction theorem remains open

## 1. Result of the audit

The existing conjectural chain used

\[
\mathrm{RH}\Longrightarrow\mathrm{AllSlopeQQRH}
\overset{C1}{\Longrightarrow}\mathrm{CONJECTURE\_ZETA\_ODD}
\Longrightarrow\forall k\ge1,\ \zeta(2k+1)\notin\mathbb Q,
\]

where `C1 = QQRHPrimitiveContentBridge` asserted that zero exclusion somehow
produced the reduced-denominator certificates

\[
B\Delta_{k,J,n}<q_{k,J,n}.
\]

The new source removes both the registered QQRH inhabitant and this broad
bridge from the forward route. It proves directly from Mathlib's literal RH
predicate that every positive-slope QQRH wedge is zero-free. It then routes RH
through a literal one-datum Riemann prime-Laguerre sequence and isolates one
finite arithmetic extraction theorem.

The resulting chain is

\[
\boxed{
\mathrm{RH}
\Longrightarrow
\mathrm{FiniteArithmeticBound}(F_\zeta)
\overset{\mathcal E_\zeta}{\Longrightarrow}
\mathrm{CONJECTURE\_ZETA\_ODD}
\Longrightarrow
\forall k\ge1,\ \zeta(2k+1)\notin\mathbb Q.
}
\tag{1}
\]

The first implication in (1) is a proof receiver under explicit standard
analytic formula/tail providers. The last implication is the previously
constructed and worker-checked uniform odd-zeta receiver. The middle
extraction \(\mathcal E_\zeta\) is the remaining novel arithmetic theorem.

Source:
[RHToOddZetaFiniteArithmetic.lean](../OddZetaConditional/RHToOddZetaFiniteArithmetic.lean).

## 2. Why the direct zero-cone route cannot prove admission

For an actual zeta zero write

\[
x=\Re\rho-\frac12,\qquad y=\Im\rho.
\]

For one canonical section, let

\[
\gamma_{k,J,n}
=q_{k,J+1,n}\bigl(\rho_{k,J+1,n}-\rho_{k,J,n}\bigr)>0.
\]

The exact project identity is

\[
\mathrm{QQRH}(\gamma^{-1/2})
\Longleftrightarrow
x^2\le\gamma y^2.
\tag{2}
\]

In reduced integer form, if

\[
\Delta=p_1q_0-p_0q_1,
\qquad
\gamma=\frac{\Delta}{q_0},
\]

then (2) is

\[
q_0x^2\le\Delta y^2.
\tag{3}
\]

Under RH, \(x=0\), so (2) and (3) hold for **every** positive \(\gamma\).
They do not force \(\gamma\to0\), do not enlarge the primitive gcd, and do
not provide a single cross-check. This is not a technical gap in the slope
parameterization; it is a direction-of-information obstruction.

The new Lean theorem

```lean
ALL_CANONICAL_ZERO_INTEGER_CONES_OF_RH
```

records exactly this unconditional geometric conclusion. It deliberately
stops before arithmetic admission.

## 3. Direct RH to all-slope QQRH

Mathlib defines RH by saying that a nontrivial zero has real part \(1/2\).
For a zero in the open critical strip, the trivial-zero and pole exceptions
are automatically excluded. Hence, for every \(m>0\),

\[
|\Im\rho|<m|\Re\rho-1/2|
\]

would become \(|\Im\rho|<0\), an impossibility. The source proves

```lean
ALL_SLOPE_QQRH_OF_RH :
  RiemannHypothesis -> LanglandsAssembly.AllSlopeQQRH
```

without using `ATierableAxiomEndpoints.qqrhEndpoint` or any copied identity
atlas. This removes one admitted endpoint from the forward route, but by
Section 2 it does not settle the arithmetic problem.

## 4. The literal Riemann prime-Laguerre sequence

The source defines a one-datum `AutomorphicData` with

\[
L(s)=\zeta(s),\qquad
\Lambda_D(n)=\Lambda(n),\qquad
P(s)=s-1.
\]

The unused direct and inverse coefficient fields are set to zero rather than
identified with unrelated data. Its finite arithmetic sequence is the
project's literal expression

\[
F_\zeta(m)
=\operatorname{poleTaylorCoefficient}(m)
-5\sum_{2\le n\le\lfloor e^{4m}\rfloor}
\frac{\Lambda(n)}{n^3}
L_m^{(1)}(5\log n).
\tag{4}
\]

The predicate

\[
\mathrm{FiniteArithmeticBound}(F_\zeta)
\]

means that for every \(b>1\) there is \(C\ge0\) such that

\[
\|F_\zeta(m)\|\le Cb^m\qquad(m\ge0).
\tag{5}
\]

The source retains four precise analytic inputs:

1. the literal Euler-product/Laguerre Taylor identity;
2. absolute summability of the prime moment at exponent \(5/4\);
3. the explicit Laguerre tail envelope at cutoff \(\lfloor e^{4m}\rfloor\);
4. subexponential Taylor control whenever the literal zeta model has no
   right-of-line zero.

The first three feed the existing theorem
`exponentialTail_of_primeMoment`; RH supplies right-zero-freeness; the fourth
then gives the Taylor bound. The existing bounded-difference theorem transfers
it to (5). Thus the source proves

```lean
RIEMANN_FINITE_PRIME_LAGUERRE_BOUND_OF_RH
```

under those four analytic providers. None of them asserts RH, odd-zeta
irrationality, canonical admission, or a denominator estimate. They are the
standard analytic formalization boundary of the finite coefficient model.

## 5. Exact remaining extraction theorem

The source introduces the package

```lean
RiemannPrimeLaguerreCanonicalExtraction
```

with the following content. For every odd weight \(k\ge1\), choose a base
\(R_k>1\). For every budget \(B\ge1\) and every actual bound

\[
\|F_\zeta(m)\|\le C R_k^m\qquad(m\ge0),
\tag{6}
\]

produce canonical indices \(J,n\) satisfying

\[
\boxed{B\Delta_{k,J,n}<q_{k,J,n}.}
\tag{7}
\]

The output (7) is the exact decidable `CrossCheck` for the fixed
Euler-Hankel roots. No arbitrary rational approximation family and no
irrationality conclusion is stored in the extraction package.

The named proposition is

```lean
CONJECTURE_RH_ODD_ZETA_EXTRACTION : Prop :=
  Nonempty RiemannPrimeLaguerreCanonicalExtraction
```

This is strictly narrower than `QQRHPrimitiveContentBridge`: its input is a
specified finite sequence with a specified exponential estimate, and its
output is the literal integer inequality.

The source proves

```lean
RH_TO_CONJECTURE_ZETA_ODD_OF_PRIME_LAGUERRE_EXTRACTION
RH_TO_ALL_ODD_ZETA_IRRATIONAL_OF_PRIME_LAGUERRE_EXTRACTION
```

with the analytic and extraction packages explicit.

## 6. A quantitative theorem that would construct the extraction

Let the normalized canonical defect be

\[
d_{k,J,n}
=\frac{\gamma_{k,J,n}}{1+\gamma_{k,J,n}}.
\]

A strong sufficient theorem is the existence, for every \(k\ge1\), of
constants \(A_k>0\), \(R_k>1\), and prescribed index maps \(J_k(m),n_k(m)\)
such that

\[
\boxed{
 d_{k,J_k(m),n_k(m)}
 \le
 A_k\frac{1+\|F_\zeta(m)\|}{R_k^m}
 \qquad(m\ge0).
}
\tag{8}
\]

Indeed, choose \(1<b<R_k\). From (5),

\[
\frac{1+\|F_\zeta(m)\|}{R_k^m}
\le R_k^{-m}+C\left(\frac b{R_k}\right)^m
\longrightarrow0.
\]

Thus (8) gives \(\inf_{J,n}d_{k,J,n}=0\), equivalently
`CONJECTURE_ZETA_ODD`.

For adjacent integral pencils \(A_iX-B_i\), put

\[
g_i=\gcd(A_i,|B_i|),\qquad
C_i=A_0B_1-B_0A_1>0.
\]

The exact arithmetic identity is

\[
\gamma=\frac{C_i}{A_0g_1},\qquad
 d=\frac{C_i}{A_0g_1+C_i}.
\tag{9}
\]

Consequently (8) asks for an amplification estimate of the form

\[
\boxed{
\frac{A_0g_1}{C_i}
\gtrsim_k
\frac{R_k^m}{1+\|F_\zeta(m)\|}
}
\tag{10}
\]

along prescribed degree-growing sections. Equation (10), not zero exclusion,
is the arithmetic theorem that would make RH imply uniform odd-zeta
irrationality.

The existing degree-escape analysis shows that for fixed \(k\ge2\), sections
with \(J\to\infty\) and degree \(n=o(J)\) cannot work. A proof of (8) or
(10) must therefore use growing degree, a bounded-shift/high-degree regime,
or another explicitly justified section.

## 7. Relation to the native zeta-three sharp route

The native sharp route already proves actual \(\zeta(3)\) irrationality from
literal principal-character sharp reconstruction. Its finite weighted-prefix
argument supplies cofinal Mangoldt/LCM budgets for the Beukers forms. That is
an important model for the arithmetic amplification in (10).

It does not close the present RH route:

- the standing sharp reconstruction is an admitted project input, not a
  consequence of RH in the current source;
- the proof is tied to the cubic Beukers family;
- it does not construct canonical cross-checks for every odd weight.

The reusable lesson is structural: analytic prime control must be connected
to the exact integer content of a special approximation family. Merely knowing
where the zeta zeros lie is insufficient.

## 8. Evidence boundary

The new source and work-check surface are prepared only:

- [RHToOddZetaFiniteArithmetic.lean](../OddZetaConditional/RHToOddZetaFiniteArithmetic.lean)
- [RHToOddZetaFiniteArithmeticWorkCheck.lean](../OddZetaConditional/RHToOddZetaFiniteArithmeticWorkCheck.lean)

No native worker was assigned for this revision, so no compilation, axiom
audit, final certification, database admission, or theorem-binary publication
is claimed.

The current strongest honest conclusion is therefore

\[
\boxed{
\mathrm{RH}
+\text{literal analytic prime-Laguerre providers}
+\mathcal E_\zeta
\Longrightarrow
\forall k\ge1,\ \zeta(2k+1)\notin\mathbb Q.
}
\]

The direct RH-to-QQRH and RH-to-zero-cone portions no longer require project
endpoint axioms. The sole genuinely new arithmetic frontier is the finite
prime-Laguerre amplification/extraction theorem (8)--(10).
