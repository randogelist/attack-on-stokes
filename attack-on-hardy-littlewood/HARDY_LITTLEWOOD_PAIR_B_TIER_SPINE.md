# Hardy–Littlewood pair B-Tier spine

Branch: `main`  
Target: B-Tier  
Date: 2026-12-07  
Package: `attack-on-hardy-littlewood`  
Provider observation: `randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`

This is a lateral number-theory spine. It does not change the frozen
`MMSM_ALL_DIMENSIONS_BOTH_DOMAINS` project goal, alter the provider pin, or
promote any research evidence.

## 1. Frozen subtarget

For every fixed positive even integer `h`, define

\[
C_h(x)=\sum_{n\le x-h}\Lambda(n)\Lambda(n+h).
\]

The Hardy–Littlewood pair target is

\[
\boxed{C_h(x)=\mathfrak S(h)x+o(x)}
\tag{HLB-Λ}
\]

with

\[
\mathfrak S(h)
=
2C_2\prod_{\substack{p\mid h\\p>2}}\frac{p-1}{p-2},
\qquad
C_2=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right).
\]

After removal of proper prime powers and partial summation, the prime-only form
is

\[
\boxed{
\#\{p\le x:p+h\text{ prime}\}
\sim
\mathfrak S(h)\frac{x}{(\log x)^2}.
}
\tag{HLB-P}
\]

The quantifier is **fixed gap first, then `x → ∞`**. Uniformity for a growing
gap window is a separate stronger target.

## 2. Selected spine

```text
A0  fixed positive even gap and singular series
 |
A1  local Euler factors and Ramanujan expansion
 |
A2  exact positive Fourier selectors for one fixed sideband h
 |
A3  Mellin representation of the smoothed prime polynomial
 |
F1  PAIR_LOGDERIV_GRAM_PACKAGE                         OPEN
 |     - RH or an explicit crossed-zero substitute
 |     - a uniform differentiated log-derivative pair mean
 |     - its diagonal and singular-series main terms
 |     - moving-test uniformity for the Mellin/selector family
 |
B1  weighted fixed-gap von Mangoldt correlation
 |
B2  unsmoothing and proper-prime-power removal
 |
R0  HLB-Λ for every fixed positive even h
 |
R1  HLB-P for every fixed positive even h
 |
+---- E1 finite Toeplitz Gram equivalence
+---- E2 band-limited Gram equivalence
+---- E3 Chebyshev-energy curvature equivalence
+---- E4 renormalized Ramanujan Gram equivalence
```

`F1` is the only selected genuinely two-point research frontier. The other
nodes remain separate obligations until formalized, but they are classical or
finite/exact bridges rather than a new prime-pair theorem.

## 3. Literature-backed conditional route

SeungJu Lee, *The Hardy–Littlewood asymptotic for prime pairs of fixed even
difference from a uniform zeta-ratios conjecture*, arXiv:2610.32672v2,
proves `(HLB-Λ)` and `(HLB-P)` for every fixed positive even gap from a
restricted uniform two-over-two zeta-ratios formula. The stated ratios
hypothesis allows a power error `O(U^(θ+ε))` for

\[
\frac12\le \theta < \frac{39-\sqrt{177}}{32},
\]

with real parts of the four shifts in `[3/64,5/64]` and bounded moving
imaginary parts. The proof differentiates the ratios formula, performs Mellin
inversion, uses two nonnegative time weights with equal diagonal terms and
opposite gap-`h` coefficients, and then removes smoothing and proper prime
powers.

Primary references:

- https://arxiv.org/abs/2610.32672
- G. H. Hardy and J. E. Littlewood, *Some problems of Partitio numerorum III*,
  Acta Mathematica 44 (1923), DOI `10.1007/BF02403921`.

The present project strengthens the **interface**, not the published theorem:
its primitive open node is the differentiated pair-Gram package actually used
by the receiving argument, rather than the full four-shift ratios formula.
That reduction must retain every uniformity and zero-control estimate needed by
Mellin inversion. Merely writing down a pointwise logarithmic-derivative mean
is not enough.

## 4. The open analytic node

The proposition represented in Lean by
`PairStatements.uniformLogDerivativeGram` is the complete package

```text
PAIR_LOGDERIV_GRAM_PACKAGE
```

and not just one scalar limit. Its intended contents are:

1. a fixed vertical displacement `0 < η < 1/2`;
2. a uniform asymptotic for

   \[
   \int_0^U
   \frac{\zeta'}{\zeta}\!\left(\frac12+a+it\right)
   \frac{\zeta'}{\zeta}\!\left(\frac12+b-it\right)dt
   \]

   throughout the shift box required by the moving selectors;
3. exact identification of the diagonal Dirichlet series and the off-diagonal
   singular-series term;
4. sufficient error decay after Mellin inversion;
5. uniform domination permitting the moving test family;
6. RH, or a separately stated crossed-zero residue estimate of matching
   strength.

A full restricted two-over-two ratios formula is one sufficient provider. A
strictly smaller provider is acceptable only after all six clauses have been
proved from it.

## 5. AHVRPNT attachment

The project attachment is deliberately

\[
\boxed{
\mathrm{AHVRPNT}
+
\mathrm{TWO\_POINT\_INPUT}
\Longrightarrow
\mathrm{PAIR\_LOGDERIV\_GRAM\_PACKAGE}
}
\]

followed by the receiver above.

This is encoded by `AHVRPairInterface`:

```text
ahvrpnt
rhClosure       : ahvrpnt -> RH
 twoPointInput
 gramClosure    : ahvrpnt -> twoPointInput -> pair Gram package
```

The separation is essential. Fixed compact-test reconstruction, finite dual
inversion, or exact recovery of each individual `Λ(n)` does not by itself
control a quadratic statistic whose test family and integration range grow.
No diagonal limit interchange, product convergence, or correlation estimate is
inferred from one-point AHVRPNT data alone.

The public receiver is

```text
AttackOnHardyLittlewood.AHVRPNT_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
```

and visibly consumes both inputs.

## 6. Exact equivalence ribs

### E1. Finite Toeplitz Gram sections

For fixed `H`, let

\[
G_x^{(H)}(i,j)
=
\frac1x\sum_{n\le x-H}\Lambda(n+i)\Lambda(n+j),
\qquad 0\le i,j\le H.
\]

Let `d_x` be one chosen diagonal average and set

\[
\Sigma_H(i,j)=
\begin{cases}
0,&i=j,\\
\mathfrak S(|i-j|),&i\ne j.
\end{cases}
\]

For every fixed `H`, diagonal shifts differ by `o(1)`. Hence

\[
\boxed{
\text{HLB-Λ for all fixed gaps}
\Longleftrightarrow
\|G_x^{(H)}-d_xI-\Sigma_H\|_{\mathrm{op}}\to0
\text{ for every fixed }H.
}
\]

One direction is entrywise assembly; the reverse direction reads the
`(0,h)` entry of any section with `H ≥ h`.

### E2. Band-limited positive selectors

For one fixed gap `h`, choose two nonnegative time weights whose Fourier
transforms have the same zero-frequency coefficient, opposite coefficients at
`±h`, and no other positive integral sideband in their support. Applied to the
same prime Dirichlet polynomial, their quadratic forms have a common diagonal
term and opposite `h`-correlation terms. Subtraction therefore isolates the
weighted shifted correlation.

The exact equivalence uses the full selector/Mellin definitions. The global
log-derivative Gram package is a sufficient provider for all these fixed-gap
selector statements.

### E3. Chebyshev-energy curvature

Let

\[
\Psi_x(u)=\sum_{n\le x}\Lambda(n)\mathbf 1_{[n,\infty)}(u),
\qquad
F_x(H)=\int_{\mathbb R}|\Psi_x(u+H)-\Psi_x(u)|^2du.
\]

Finite interval-overlap algebra gives, for every positive integer `h`,

\[
\boxed{
F_x(h+1)-2F_x(h)+F_x(h-1)
=
2\sum_{n+h\le x}\Lambda(n)\Lambda(n+h).
}
\]

Thus `(HLB-Λ)` is exactly the asymptotic discrete curvature law

\[
\frac{F_x(h+1)-2F_x(h)+F_x(h-1)}{x}
\longrightarrow 2\mathfrak S(h).
\]

### E4. Renormalized Ramanujan Gram

For nonzero `h`, the singular series has the Ramanujan expansion

\[
\mathfrak S(h)
=
\sum_{q\ge1}\frac{\mu(q)^2}{\phi(q)^2}c_q(h).
\]

For fixed `H`, define

\[
R_{H,Q}(i,j)
=
\sum_{q\le Q}\frac{\mu(q)^2}{\phi(q)^2}c_q(i-j).
\]

Each `R_{H,Q}` is positive semidefinite because it is a finite sum of rank-one
Fourier Gram matrices. Its diagonal is

\[
L_Q=\sum_{q\le Q}\frac{\mu(q)^2}{\phi(q)}.
\]

For every fixed finite section,

\[
\boxed{
R_{H,Q}-L_QI\longrightarrow\Sigma_H.
}
\]

Consequently the finite Toeplitz formulation and the renormalized Ramanujan
Gram formulation are the same fixed-section target.

## 7. Lean source map

```text
AttackOnHardyLittlewood/PairCore.lean
  FixedEvenGap
  PairStatements
  PairBridgeSpine
  AHVRPairInterface

AttackOnHardyLittlewood/PairEndpoint.lean
  ALL_WEIGHTED_IFF_ALL_PRIME_PAIRS
  HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV
  HARDY_LITTLEWOOD_PAIR_IFF_FINITE_TOEPLITZ_GRAM
  HARDY_LITTLEWOOD_PAIR_IFF_BANDLIMITED_GRAM
  HARDY_LITTLEWOOD_PAIR_IFF_CHEBYSHEV_CURVATURE
  HARDY_LITTLEWOOD_PAIR_IFF_RENORMALIZED_RAMANUJAN_GRAM
  HARDY_LITTLEWOOD_PAIR_EQUIVALENCE_ATLAS
  AHVRPNT_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
```

The current Lean layer is proposition-level assembly. It does not yet define
`Λ`, `ζ`, the singular series, the finite matrices, the Chebyshev energy, or
the analytic estimates. Those literal realizations are the next formalization
batch.

## 8. Admission register

| ID | Obligation | Classification | Current state |
|---|---|---|---|
| A0 | fixed even-gap and singular-series definitions | routine | paper-defined |
| A1 | Euler product and Ramanujan expansion | classical | not native here |
| A2 | two positive sideband selectors | classical analytic | not native here |
| A3 | Mellin representation and contour bookkeeping | classical analytic | not native here |
| F1 | pair log-derivative Gram package | research frontier | open |
| B1 | Gram package to weighted HLB | conditional bridge | abstract receiver prepared |
| B2 | prime-power removal and unsmoothing | classical | abstract receiver prepared |
| E1 | Toeplitz Gram equivalence | finite/exact | abstract receiver prepared |
| E2 | band-limited equivalence | exact after definitions | abstract receiver prepared |
| E3 | Chebyshev curvature identity | finite/exact | abstract receiver prepared |
| E4 | Ramanujan Gram equivalence | classical/finite-section | abstract receiver prepared |

“Abstract receiver prepared” means the logical composition exists as Lean
source. It is not evidence that the underlying mathematical provider has been
formalized or proved.

## 9. Stronger branches not admitted into the spine

### Uniform growing-gap window

A strictly stronger target is

\[
\sup_{\substack{2\le h\le H(x)\\2\mid h}}
\left|
\frac1x\sum_{n\le x-h}\Lambda(n)\Lambda(n+h)-\mathfrak S(h)
\right|\to0
\]

for some `H(x) → ∞`. This requires selector and error estimates uniform in a
moving sideband and does not follow formally from the fixed-gap spine.

### General prime `k`-tuple tensor hierarchy

For distinct fixed shifts `h_1,...,h_k`, the next layer is

\[
\frac1x\sum_{n\le x}\prod_{j=1}^k\Lambda(n+h_j)
\longrightarrow
\mathfrak S(\{h_1,\ldots,h_k\}).
\]

The pair Gram law is the `k=2` layer. Higher `k` requires genuine tensor
moments and collision-partition renormalization; it is not a consequence of
the quadratic spine.

## 10. Existing affine companion track

The earlier package objects for the affine pair `n` and `2*k*n+1` remain in
`Core.lean` and `Endpoint.lean`. They are a companion application, not the
fixed-difference Conjecture B target. No existing endpoint is deleted or
reinterpreted by this spine.

## 11. Evidence and execution boundary

Prepared source is not a verified proof. No Lean, Lake, or kernel command was
run in the assistant workspace. No native request was submitted because no
exact WSL-Leaner worker was assigned for this batch.

A later native work check must bind one immutable request to:

```text
repository: randogelist/attack-on-stokes
package: attack-on-hardy-littlewood
target: +AttackOnHardyLittlewood:leanArts
worker: explicitly assigned leaner-e slot
```

A successful native work check would validate only the proposition-level
assembly at its exact source commit. It would not prove `F1`, certify the
Hardy–Littlewood conjecture, constitute final certification, admit a theorem to
a database, or publish a verified binary.
