# OZDI_asym · Fixed finite families

Both Lean 4.33.0 targets passed separate native work checks on `leaner-e-02` at [source `d32b4db2a5`](https://github.com/randogelist/attack-on-stokes/commit/d32b4db2a58ec504291d0f4a971e66629c16db1a) on 2026-12-19.

| Target | Immutable request | Compiler result |
|---|---|---|
| `+OZDI_asym.main:leanArts` | [Core](https://github.com/randogelist/test/blob/02a0ee7f846dcad9494638288762fd9b62e08ede/requests/ozdi-asym-d32b4db2a5-e02.json) | [Exit code 0](https://github.com/randogelist/test/actions/runs/50429555849/job/155599406031) |
| `+OZDI_asym.Growth:leanArts` | [Growth](https://github.com/randogelist/test/blob/cd3e50c678f9dcbf0a1068ad6941813c6c1aba4a/requests/ozdi-asym-growth-d32b4db2a5-e02.json) | [Exit code 0](https://github.com/randogelist/test/actions/runs/50429940838/job/155600717531) |

These checks cover the listed targets. An independent kernel audit and final certification remain outside their scope.

The core theorem is `Secondgen.Admission.OZDI_asym` in [main.lean](OZDI_asym/main.lean). Given a finite collection of polynomials with fixed complex coefficients in odd zeta values and derivatives, all its nonzero members satisfy

\[
 |P(Z(r))|>(r+1)^{-2r}
\]

for all sufficiently large shifts. Here \(Z(r)_{k,m}=\zeta^{(m)}(2(k+r)+3)\). A constant depending only on the family bounds the total number of exceptions in every interval. A polynomial may have any finite degree. There is no prescribed exponential growth of the test heights in this theorem.

The [growth theorem](OZDI_asym/Growth.lean) `Secondgen.Admission.OZDI_asym_growing` applies to any sequence of finite batches $S_0,S_1,\ldots$. It gives a nondecreasing schedule $d(r)\to\infty$ such that at every shift $r$, all nonzero tests in every batch $S_j$ with $j<d(r)$ satisfy the same strict inequality. The batches need not be nested. The theorem gives no prescribed rate for $d(r)$.

## Package layout

The archive adds a single sibling directory to [the pinned project tree](https://github.com/randogelist/attack-on-stokes/tree/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839). It relies on the existing local path packages in that source tree. It contains no compiler, external packages or compiled artifacts.

| Item | Selection |
|---|---|
| Package directory | `OZDI_asym` |
| Primary module target | `+OZDI_asym.main:leanArts` |
| Optional module target | `+OZDI_asym.Growth:leanArts` |
| Default library | `OZDIAsymCore` |
| Source baseline | `a4f8c9c8eb8955ba45bf17e37a307bed1b13e839` |

The default library excludes the optional growth theorem. The native core build resolved the local dependencies using the path manifest prepared from the project manifests for Secondgen and IrrationalityOperator.

## Source map

1. [Series.lean](OZDI_asym/Spine/Series.lean) identifies each polynomial with a Dirichlet convolution series, including the constant term.
2. [Prime.lean](OZDI_asym/Spine/Prime.lean) applies GP separation on the primes and the FDSP₂ prime-coefficient criterion to obtain a nonzero coefficient.
3. [Leading.lean](OZDI_asym/Spine/Leading.lean) takes the first surviving coefficient and proves a common numerical threshold.
4. [Windows.lean](OZDI_asym/Spine/Windows.lean) takes a finite intersection of tails and bounds the exceptional count.
5. [Growth.lean](OZDI_asym/Growth.lean) gives an optional nondecreasing schedule tending to infinity for any sequence of finite test batches. It gives no prescribed rate.

The inputs do not include CX_BR, RH or P-admission. Algebraic independence of arithmetic functions under Dirichlet convolution occurs before evaluation. Algebraic independence of a numerical tuple at one shift remains open.
