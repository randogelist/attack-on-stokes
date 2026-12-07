# Constructive first-return front door at `20 mod 27`

## Shortcut dynamics

Let

\[
T(n)=\begin{cases}
n/2,&2\mid n,\\
(3n+1)/2,&2\nmid n.
\end{cases}
\]

Set

\[
S_{27}=\{n\ge 1:n\equiv20\pmod{27}\}.
\]

`FrontierSuper.FirstReturn27 m n` means that `n,m ∈ S₍₂₇₎`, that
`T^r(n)=m` for some `r>0`, and that no intermediate positive iterate before
`r` lies in `S₍₂₇₎`.

## Passed abstract reduction

A natural-valued function `rank : ℕ → ℕ` is a return ranking when

\[
m\prec_{27} n\Longrightarrow \operatorname{rank}(m)<\operatorname{rank}(n).
\]

The formal reduction is

\[
\text{BadOrbitHits}(S_{27})
+\text{ReturnRanking}_{27}(\operatorname{rank})
\Longrightarrow \text{Collatz}.
\]

The proof selects the first positive section return of a hypothetical bad
section point and performs strong induction on `rank`. Ordinary Collatz then
follows from the already proved shortcut-to-ordinary simulation.

Endpoints:

```text
FrontierSuper.BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_SHORTCUT_COLLATZ
FrontierSuper.BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_COLLATZ
```

## Finite residue certificate

A `FiniteReturnCertificate27` contains only finite data:

```text
stateCount     positive residue modulus
stateRank      rank table on Fin stateCount
edges          finite list of (target, source) residue edges
```

The state of `n` is `n mod stateCount`. The executable checker verifies
strict rank decrease on every listed edge. Its soundness is proved by
structural recursion on the finite edge list.

The remaining coverage condition is explicit:

\[
\forall m,n,\quad
m\prec_{27}n
\Longrightarrow
(m\bmod M,n\bmod M)\in E.
\]

Thus

\[
\text{BadOrbitHits}(S_{27})
+\operatorname{ValidFiniteReturnCertificate}_{27}(C)
\Longrightarrow \text{Collatz}.
\]

Endpoints:

```text
FrontierSuper.checkRankEdges_sound
FrontierSuper.returnRanking27_of_finiteCertificate
FrontierSuper.FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
FrontierSuper.FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
```

## Capture decomposition

For every natural-number orbit, exactly one of the following need not hold,
but at least one does:

```text
OrbitUnbounded n
OrbitRepeats n
```

The finite-range/pigeonhole argument proving this dichotomy is formalized in
`FrontierSuper.Capture27`.

The published `20 mod 27` strongly-sufficient input is exposed as two clauses:

```text
DivergentOrbitHitsTwentyModTwentySeven
NontrivialCycleHitsTwentyModTwentySeven
```

These imply `BadOrbitHitsTwentyModTwentySeven`. Combining this capture bridge
with a valid finite return certificate yields the final constructive receiver:

```text
FrontierSuper.MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
FrontierSuper.MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
```

## Remaining constructive obligation

The new object to construct is one explicit modulus `M`, rank table, and edge
list for which the finite Boolean rank check succeeds and the first-return
coverage theorem is proved. No prime-distribution, GRH, spectral-frontier, or
limit-exchange hypothesis is required by this route.

A source build or work-check pass establishes only the stated conditional
bridge. It does not supply the Monks literature theorem inside Lean, a valid
coverage certificate, final certification, or unconditional Collatz.
