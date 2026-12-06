# CONJECTURE_ZETA_ODD — uniform irrationality closure

## Selected endpoint

The main target is

\[
\boxed{
\mathrm{CONJECTURE\_ZETA\_ODD}
\Longrightarrow
\forall k\in\mathbb N,\ k\ge1\Longrightarrow
\zeta(2k+1)\notin\mathbb Q.
}
\]

The conjecture retains its frozen canonical arithmetic definition.
The uniform structural argument is derived in the source; it is not
an extra axiom or a caller-supplied provider in this endpoint.

The public Lean signature is:

```lean
AttackOnZeta.CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL :
  AttackOnZeta.CONJECTURE_ZETA_ODD →
    ∀ k : ℕ, 1 ≤ k → Irrational (AttackOnZeta.oddZeta k)
```

The opt-in axiom module uses its one existing conjecture axiom to obtain:

```lean
AttackOnZeta.ConjectureZetaOddAxiomInput.ALL_ODD_ZETA_IRRATIONAL :
  ∀ k : ℕ, 1 ≤ k → Irrational (AttackOnZeta.oddZeta k)
```

## 1. Actual scalar moments at every odd weight

Fix k≥1 and write

\[
c_k=\frac{2^{2k}}{2^{2k}-1},\qquad
w_k(t)=\frac{t^{2k}e^{-t}}{(2k)!},\qquad
y(t)=\frac{1-e^{-t}}2.
\]

For t>0, the density w_k is positive and 0<y(t)<1/2.
The normalized Gamma integral gives

\[
\int_0^\infty \frac{t^{2k}e^{-ct}}{(2k)!}\,dt
=\frac1{c^{2k+1}}\qquad(c>0).
\]

The eta kernel is K_k(t)=w_k(t)/(1+e^{-t}).
The proof uses the absolutely integrable series

\[
\frac{t^{2k}e^{-(n+1)t}}{(2k)!}
-
2\frac{t^{2k}e^{-2(n+1)t}}{(2k)!}
\]

to obtain the actual zeta identification

\[
\int_0^\infty K_k(t)\,dt
=(1-2^{-2k})\zeta(2k+1).
\]

The finite binomial expansion and finite geometric remainder then give,
for the frozen canonical Euler sums L_{k,J},

\[
\boxed{
E_{k,J}:=\zeta(2k+1)-L_{k,J}
=c_k\int_0^\infty K_k(t)y(t)^J\,dt.
}
\]

This step identifies the literal odd-zeta value and literal rational
Euler sums. It does not choose an arbitrary moment sequence.

## 2. Positive Gram matrices and half-contraction

Define

\[
H_{k,J,n}=[E_{k,J+i+j}]_{0\le i,j\le n},
\qquad
P_a(y)=\sum_{i=0}^n a_i y^i.
\]

The exact finite expansion yields

\[
a^\top H_{k,J,n}a
=c_k\int_0^\infty K_k(t)y(t)^J P_a(y(t))^2\,dt.
\]

For a nonzero coefficient vector, the polynomial cannot vanish on the
whole attenuation interval. Continuity and strictly positive density on
a nonempty open set make this integral strictly positive.

Multiplying the integrand by y(t)<1/2 gives

\[
a^\top H_{k,J+1,n}a\le
\frac12 a^\top H_{k,J,n}a.
\]

These facts construct the intermediate GramProviders record for every
k≥1. No Gram provider is assumed in the final closure.

## 3. The canonical rational root is the attained Gram minimum

Let u be the all-ones vector and

\[
g_{k,J,n}=u^\top H_{k,J,n}^{-1}u>0.
\]

The finite rank-one determinant identity for the canonical pencil gives

\[
\det[X-L_{k,J+i+j}]
=\det(H_{k,J,n})
\bigl(1+(X-\zeta(2k+1))g_{k,J,n}\bigr).
\]

Its positive slope makes the frozen rational quotient the actual root:

\[
\rho_{k,J,n}
=\zeta(2k+1)-\frac1{g_{k,J,n}}.
\]

The positive error is the attained normalized quadratic minimum

\[
\varepsilon_{k,J,n}
=\min_{u^\top a=1}a^\top H_{k,J,n}a
=\frac1{g_{k,J,n}}>0.
\]

Using a minimizing vector at shift J as a trial vector at J+1 gives

\[
0<\varepsilon_{k,J+1,n}
\le\frac12\varepsilon_{k,J,n}.
\]

Thus both fields of the canonical StructuralProviders record are
constructed uniformly in k.

## 4. The conjecture supplies the only arithmetic input

Set
\[
\delta_{k,J,n}=\rho_{k,J+1,n}-\rho_{k,J,n}.
\]
The two structural inequalities imply
\[
0<\zeta(2k+1)-\rho_{k,J+1,n}\le\delta_{k,J,n}.
\]

The conjecture provides, for every positive budget B, a pair J,n with

\[
B\,\operatorname{den}(\rho_{k,J+1,n})\,\delta_{k,J,n}<1.
\]

If the actual odd zeta value were a reduced rational with denominator q,
its positive difference from the advanced rational root would be at least
1/(q·den(ρ_{k,J+1,n})). Choosing B=q contradicts the displayed certificate.
This proves the uniform implication.

## 5. Source dependency order

| Source module | Role |
|---|---|
| OddZetaEulerHankel | Frozen canonical rational family |
| OddZetaEulerStructure | Finite determinant/minimum argument from the two Gram facts |
| OddZetaEulerAnalytic | Actual all-odd Gamma, eta, and Euler remainder identity |
| OddZetaEulerMomentConstruction | Proves the two Gram facts from the actual scalar moments |
| OddZetaUniformStructuralClosure | Supplies canonicalStructuralProviders and the conjecture-only implication |
| ConjectureZetaOddAxiomInput | Applies the one explicit conjecture axiom to the uniform implication |

The existing generic explicit-provider receivers remain available.
The selected uniform endpoint does not expose their provider argument.

## 6. Native work-check boundary

The assigned worker remains leaner-e-01. The target is

```text
package: attack-on-zeta
target: +OddZetaConditional.ConjectureZetaOddAxiomInputWorkCheck:leanArts
```

Two typed examples in the target require exactly the conjecture-only
implication and the closed all-odd signature under the axiom input.
An accidental extra structural argument therefore fails the target.

The target prints axioms for the constructed structural record,
the public implication, and the axiom-input endpoints. At source
`42a9af5999d3b5adf003f981a67a9e2f2487303c`, the assigned worker recorded
native build exit 0. The structural construction and implication printed
only `propext`, `Classical.choice`, and `Quot.sound`. The closed all-odd
endpoint additionally printed only the existing `conjectureZetaOdd` axiom.
Both typed examples passed with no structural-provider caller argument.

The earlier retry at source 0e519f146b2d7b19325e11dd495450392656bcae passed
with exit 0 and matching printed axiom dependencies. Its all-odd theorem
still had a StructuralProviders argument. That scoped pass is preserved in
[the earlier record](CONJECTURE_ZETA_ODD_AXIOM_INPUT_WORK01_R2.json); it does
not verify these new uniform proof bodies.

The exact result is preserved in
[CONJECTURE_ZETA_ODD_UNIFORM_WORK01.json](CONJECTURE_ZETA_ODD_UNIFORM_WORK01.json)
and the [native job](https://github.com/randogelist/test/actions/runs/47695925083/job/146228828170).
A native work pass, final certification, and a proof of the conjecture
remain distinct claims. The later
[project attachments](CONJECTURE_ZETA_ODD_PROJECT_LINKS.md) require their
own native evidence. No unconditional irrationality claim is made here.
