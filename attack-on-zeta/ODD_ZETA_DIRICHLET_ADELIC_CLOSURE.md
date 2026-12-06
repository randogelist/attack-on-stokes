# Primitive Dirichlet GRH to uniform odd-zeta irrationality

Date: 6 December 2026  
Branch: `main`  
Target: B-Tier  
Canonical anchor: `CONJECTURE_ZETA_ODD`  
Named generalized target: `ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS`

## 1. The constructed chain

The new source separates the requested chain into independently replaceable
edges:

\[
\boxed{
\begin{aligned}
\mathrm{PrimitiveDirichletGRH}
&\xRightarrow[\text{exact model}]{E_0}
\mathrm{CharacterwiseFinitePrimeLaguerreBounds}\\
&\xRightarrow{A_\infty}
\mathrm{CanonicalArchimedeanHeightStages}\\
&\xRightarrow{A_f}
\mathrm{CanonicalPrimePowerContent}\\
&\xRightarrow[\text{integer algebra}]{E_3}
\mathrm{UniformGlobalContentSurplus}\\
&\xLeftrightarrow[\text{exact}]{E_4}
\mathrm{CONJECTURE\_ZETA\_ODD}\\
&\xRightarrow[\text{existing uniform receiver}]{E_5}
\forall k\ge1,\quad \zeta(2k+1)\notin\mathbb Q.
\end{aligned}
}
\]

The arrows `E0`, `E3`, `E4`, and `E5` now have Lean proof bodies. The two
new mathematical obligations are exactly `A_infinity` and `A_f`:

```lean
LaguerreArchimedeanHeightBridge M
FinitePlaceContentSurplus M
```

No inhabitant of either proposition is declared. Primitive Dirichlet GRH is
also an ordinary hypothesis, not a new project axiom.

## 2. First edge: literal primitive GRH to characterwise finite arithmetic

The source
[`PrimitiveDirichletLaguerreBounds.lean`](OddZetaConditional/PrimitiveDirichletLaguerreBounds.lean)
defines a uniform character-indexed arithmetic model.

A `PrimitiveCharacter` carries:

- a modulus `q`;
- a proof `q != 0`;
- a complex Dirichlet character modulo `q`;
- its primitive-character proof.

A `Model` carries one actual `AutomorphicData`, together with:

1. `datumOf`: a datum for every primitive character;
2. `characterOf`: a primitive character detecting every datum's zeros;
3. `zero_readout`: every nontrivial zero of the datum is a zero of that
   character's literal Dirichlet L-function;
4. `specialization`: exact equality of the datum's von Mangoldt coefficient
   with the literal Dirichlet AHVRPNT coefficient;
5. the project's existing `EquivalenceConditions` for that arithmetic model.

The literal finite coefficient is

\[
F_{\chi}(m)
=
\operatorname{poleTaylorCoefficient}_{\chi}(m)
-5\,\operatorname{dirichletLaguerreWindow}
  \bigl(\chi,m,\lfloor e^{4m}\rfloor\bigr).
\]

The existing project identity
`finitePrimeLaguerre_eq_dirichletWindow` proves that this is exactly the
finite prime--Laguerre statistic of the selected datum. The existing theorem
`GRAND_RH_iff_finiteArithmeticBound` then gives

\[
\mathrm{PrimitiveDirichletGRH}
\Longrightarrow
\forall\chi\text{ primitive},\quad
F_{\chi}\text{ is subexponential}.
\]

The exact theorem is

```lean
characterwiseFiniteBounds_of_primitiveDirichletGRH
```

This implication is conditional on the displayed `Model` data. In particular,
primitive GRH does not manufacture the coefficient specialization or the
analytic equivalence package.

Three project entry points are retained:

- literal primitive GRH;
- primitive-character PLSI spectral conservation, through the existing
  `PLSI_SPECTRAL_CONSERVATION_IFF_PRIMITIVE_DIRICHLET_GRH` theorem;
- sharp AHVRPNT reconstruction, through the existing
  `AHVRPNT_SHARP_CUTOFF_TO_GRH` theorem and all of its explicit providers.

The selected external identity atlas has an abstract `primitiveGRH` node. It
is connected only through the explicit proposition

```lean
SelectedPrimitiveGRHIdentification
```

rather than silently identified with the literal Poisson--Lelong definition.

## 3. Exact canonical arithmetic at the bottom of the chain

For adjacent reduced canonical roots

\[
\rho_0=\frac{p_0}{q_0},\qquad
\rho_1=\frac{p_1}{q_1},
\]

put

\[
\Delta=p_1q_0-p_0q_1>0.
\]

The exact budget certificate is

\[
\boxed{B\Delta<q_0.}
\]

This is the existing decidable `CrossCheck`.

The source
[`CanonicalPrimeContentClosure.lean`](OddZetaConditional/CanonicalPrimeContentClosure.lean)
introduces the apparently weaker finite-place statement

\[
\exists Q:\quad Q\mid q_0\quad\text{and}\quad B\Delta<Q.
\]

It proves this is equivalent to `CrossCheck`: the forward direction chooses
`Q=q_0`; the reverse direction uses `Q <= q_0`.

Thus the newly named node

```lean
UniformGlobalContentSurplus
```

satisfies the exact equivalence

```lean
CONJECTURE_ZETA_ODD_IFF_UNIFORM_GLOBAL_CONTENT_SURPLUS
```

with no analytic hypothesis.

## 4. Prime-by-prime content packet

For one canonical section and one height `H`, the finite-place packet

```lean
PrimePowerFactorAt r J n H
```

contains:

- a finite set of primes `S`;
- positive local exponents `e_p`;
- each local divisibility `p^(e_p) | q_0`;
- divisibility of the complete product
  \(Q=\prod_{p\in S}p^{e_p}\) into `q_0`;
- the height domination `H <= Q`.

If the archimedean stage gives

\[
B\Delta<H,
\]

then the finite-place packet gives

\[
B\Delta<H\le Q\le q_0,
\]

which is the exact canonical certificate.

The product-divisibility field is currently retained explicitly. A later
localization refinement can derive it from pairwise coprimality of distinct
prime powers, but this elementary compression is not the research frontier.
The difficult point is producing exponents whose total product dominates the
archimedean height.

## 5. The two remaining conjectural laws

### 5.1 Archimedean bridge `A_infinity`

For every odd weight `k` and budget `B`, characterwise finite Laguerre bounds
must produce:

- a primitive character `chi`;
- a Laguerre index `m`;
- canonical section indices `J,n`;
- a natural height `H`;

such that

\[
B\Delta_{k,J,n}<H
\]

and

\[
H\le
(B+1)\bigl(1+\lVert F_{\chi}(m)\rVert\bigr).
\]

This is the precise type

```lean
LaguerreArchimedeanHeightBridge M
```

The law is not merely a size estimate. It must choose a canonical
Euler--Hankel section whose cross-numerator is controlled by one of the
actual characterwise finite prime--Laguerre coefficients.

A likely decomposition is:

1. use character orthogonality to recover residue-class prime windows;
2. express the relevant cleared Hankel minors and adjacent cross-determinant
   through finite combinations of those windows;
3. control the interpolation coefficients uniformly in the chosen section;
4. choose a degree-growing regime, since the existing degree-escape estimate
   rules out `J -> infinity` with `n=o(J)` for fixed odd weight at least five.

### 5.2 Finite-place bridge `A_f`

Every archimedean stage must produce a prime-power packet dividing the previous
reduced denominator and satisfying

\[
H\le\prod_{p\in S}p^{e_p}.
\]

This is

```lean
FinitePlaceContentSurplus M
```

Equivalently, one needs a set of primes for which

\[
\sum_{p\in S} e_p\log p\ge\log H
\]

and

\[
e_p\le v_p(q_{k,J,n}).
\]

This is where characterwise information must become genuinely p-adic or
congruential. Complex GRH bounds alone do not imply these valuations.
Potential donor mechanisms include:

- character orthogonality followed by exact congruences of the cleared moment
  matrix;
- local determinant identities modulo powers of primes;
- a p-adic interpolation of the same finite prime windows;
- effective comparison with an odd-zeta motivic period matrix;
- a Smith-normal-form description of the bordered Hankel pencil.

The target is not a bound for an arbitrary clearing denominator. It concerns
the **reduced** previous denominator, so any common scaling cancels out.

## 6. Named generalized-RH target

The integrated source
[`PrimitiveDirichletAdelicClosure.lean`](OddZetaConditional/PrimitiveDirichletAdelicClosure.lean)
defines

```lean
ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS M
```

by

\[
\boxed{
\mathrm{PrimitiveDirichletGRH}
\land A_\infty(M)
\land A_f(M).
}
\]

It proves

```lean
ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_CONJECTURE_ZETA_ODD
ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_TO_ALL_ODD_ZETA_IRRATIONAL
```

and the expanded atlas

```lean
ODD_ZETA_DIRICHLET_ADELIC_GRH_PLUS_IFF_CHAIN
```

whose right side displays all four nodes:

1. literal primitive Dirichlet GRH;
2. characterwise finite prime--Laguerre bounds;
3. `A_infinity`;
4. `A_f`.

## 7. Interconnections with project endpoints

The chain now has these exact entry points:

\[
\begin{aligned}
\text{primitive PLSI conservation}
&\Longrightarrow \mathrm{PrimitiveDirichletGRH},\\
\text{sharp AHVRPNT + five analytic providers}
&\Longrightarrow \mathrm{PrimitiveDirichletGRH},\\
\text{selected abstract primitive node}
&\xRightarrow{\text{explicit identification}}
\mathrm{PrimitiveDirichletGRH}.
\end{aligned}
\]

All three then feed the same characterwise Laguerre node. With `A_infinity`
and `A_f`, each produces the actual all-odd irrationality conclusion.

The broader project atlas can therefore be written as

\[
\boxed{
\begin{aligned}
&\bigl(
\mathrm{PrimitiveDirichletGRH}
\ \text{or}\
\mathrm{PrimitivePLSI}
\ \text{or}\
\mathrm{SharpAHVRPNT}
\bigr)\\
&\qquad\Longrightarrow
\mathrm{CharacterwiseFinitePrimeLaguerreBounds}\\
&\qquad\xRightarrow{A_\infty+A_f}
\mathrm{CONJECTURE\_ZETA\_ODD}\\
&\qquad\Longrightarrow
\mathrm{SmallIntegerForms}\ /
\mathrm{QuadraticWitness}\\
&\qquad\Longrightarrow
\forall k\ge1,\quad\zeta(2k+1)\notin\mathbb Q.
\end{aligned}
}
\]

The GP/GGH connection remains available at the canonical admission node:
`CONJECTURE_ZETA_ODD` is equivalent to canonical score saturation. A separate
quantitative transport is still required to identify those canonical scores
with the actual GGH/MMSM finite-section packets.

## 8. Worker decomposition

All requests are pinned to source
`8d73a9ff6d8aa88931fb2ba65e29f5908eb87330`.

| Edge | Worker | Immutable request | Target | Last bound observation |
|---|---|---|---|---|
| Primitive GRH -> characterwise Laguerre bounds | `leaner-e-02` | `czo-dirichlet-laguerre-w02-8d73a9ff6d8a-r1` | `+OddZetaConditional.PrimitiveDirichletLaguerreBoundsWorkCheck:leanArts` | scheduler run `47707276491`, in progress |
| Exact prime-content equivalence | `leaner-e-03` | `czo-prime-content-w03-8d73a9ff6d8a-r1` | `+OddZetaConditional.CanonicalPrimeContentClosureWorkCheck:leanArts` | scheduler run `47707286550`, in progress |
| Integrated conditional closure | `leaner-e-04` | `czo-dirichlet-adelic-w04-8d73a9ff6d8a-r1` | `+OddZetaConditional.PrimitiveDirichletAdelicClosureWorkCheck:leanArts` | scheduler run `47707296962`, in progress |

The scheduler states were read once after publication. They are not terminal
compiler results. No polling, local Lean/Lake execution, local kernel audit,
or fallback compilation was used.

## 9. Evidence boundary

The current state is:

- source published on `main`;
- three immutable native requests submitted to explicitly assigned workers;
- no terminal native result yet observed;
- `A_infinity` and `A_f` remain open mathematical inputs;
- no final certification, database admission, or theorem-binary publication.

A native pass would verify the conditional composition and axiom readouts at
the exact pinned source. It would not prove primitive Dirichlet GRH or either
adelic bridge.
