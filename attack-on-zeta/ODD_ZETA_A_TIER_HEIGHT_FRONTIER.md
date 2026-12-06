# Odd-zeta A-Tier height frontier

## Scope

This note records the reduced exact frontier connecting the fixed canonical
Euler--Hankel conjecture to the project's literal primitive Dirichlet GRH,
prime--Laguerre, PLSI, and sharp-AHVRPNT endpoints.

It does not assert Primitive Dirichlet GRH, the remaining height producer, the
canonical conjecture, or odd-zeta irrationality unconditionally.

## Exact finite arithmetic core

For the canonical rational roots

\[
r_k(J,n)=\operatorname{hankelRoot}(k,J,n),
\]

write

\[
\Delta_{k,J,n}
 =\operatorname{crossNumerator}(r_k,J,n),
\qquad
q_{k,J,n}=\operatorname{den}(r_k(J,n)).
\]

The literal reduced certificate is

\[
B\Delta_{k,J,n}<q_{k,J,n}.
\]

It is equivalent to the existence of a natural height between the two sides:

\[
\exists H\in\mathbb N,
\qquad
B\Delta_{k,J,n}<H\le q_{k,J,n}.
\]

Consequently

\[
\boxed{
\mathrm{CONJECTURE\_ZETA\_ODD}
\iff
\mathrm{UniformHeightSandwich}.
}
\]

The Lean endpoint is

```text
CanonicalHeightSandwichClosure.
  CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH
```

and the already constructed moment receiver gives

```text
CanonicalHeightSandwichClosure.
  ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_HEIGHT_SANDWICH
```

## Reduced primitive-Dirichlet target

For one arithmetic model `M`, an `ArchimedeanHeightStage M k B` selects:

- one primitive character;
- one finite prime--Laguerre index;
- one canonical section `(J,n)`;
- one natural height `H`;
- the strict lower inequality `B * Delta < H`;
- a finite archimedean control by the actual prime--Laguerre coefficient.

The direct finite-place condition is now

```text
DenominatorHeightSurplus M
```

meaning exactly

\[
H\le q_{k,J,n}
\]

for every selected stage.  The reduced generalized-RH target is

```text
ODD_ZETA_DIRICHLET_HEIGHT_GRH_PLUS M
```

with content

\[
\mathrm{PrimitiveDirichletGRH}
\land
\mathrm{LaguerreArchimedeanHeightBridge}(M)
\land
\mathrm{DenominatorHeightSurplus}(M).
\]

It implies `CONJECTURE_ZETA_ODD` and then irrationality of every actual odd
zeta value.

## Relation to prime-power packets

`FinitePlaceContentSurplus M` remains a stronger certificate format.  A packet
supplies a product of prime powers dividing the previous reduced denominator
and dominating the selected height.  Exact divisibility then proves the direct
denominator inequality.

Thus the prime packet is not an independent logical frontier:

\[
\mathrm{FinitePlaceContentSurplus}
\Longrightarrow
\mathrm{DenominatorHeightSurplus}.
\]

The missing mathematics is not the aggregation of local factors.  It is the
production of a canonical section whose reduced denominator dominates the
archimedean cross-height.

## Single named frontier

After compressing the exact equivalences, the remaining project-level target
is

```text
PRIMITIVE_DIRICHLET_GRH_TO_ODD_ZETA_HEIGHT_SANDWICH
```

namely

\[
\boxed{
\mathrm{PrimitiveDirichletGRH}
\Longrightarrow
\forall k\ge1\;\forall B\ge1\;\exists J,n,H:
B\Delta_{k,J,n}<H\le q_{k,J,n}.
}
\]

The source proves that this is equivalent to

\[
\mathrm{PrimitiveDirichletGRH}
\Longrightarrow
\mathrm{CONJECTURE\_ZETA\_ODD}.
\]

Closing it would therefore give

\[
\mathrm{PrimitiveDirichletGRH}
\Longrightarrow
\forall k\ge1,
\quad \zeta(2k+1)\notin\mathbb Q.
\]

## Project entry points

The same reduced target can be entered through existing project endpoints:

1. literal Primitive Dirichlet GRH;
2. primitive PLSI spectral conservation, through the existing PLSI/GRH
   equivalence;
3. sharp AHVRPNT, through the existing five-provider GRH receiver;
4. the selected abstract primitive-GRH atlas, after an explicit identification
   with the literal character predicate.

These entry points supply the zero-location/prime--Laguerre node.  They do not
by themselves supply the height sandwich.

## A-Tier evidence boundary

The following pieces are intended as A-Tier exact logic once their native work
checks pass:

- the finite Dirichlet prime--Laguerre identity;
- `CrossCheck <-> HeightSandwichCheck`;
- `CONJECTURE_ZETA_ODD <-> UniformHeightSandwich`;
- prime-packet surplus implies direct denominator surplus;
- reduced target implies the fixed conjecture;
- the fixed conjecture implies all odd-zeta irrationality.

The uninhabited height producer remains the research frontier.  A native work
pass for the composition does not prove that frontier and is not final
certification.
