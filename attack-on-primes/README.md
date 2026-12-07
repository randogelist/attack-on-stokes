# Attack on Primes

## Prime-root theorem and density

For `F(p) = Nat.minFac (2^p - 1)` on odd primes, a root is an odd prime
with no predecessor under F. The package now includes:

- [PrimeRootDecomposition.lean](PrimeRootDecomposition.lean): every odd
  prime has a unique root and chain depth; distinct root chains are disjoint
  and infinite. This module has a matching native worker-11 pass.
- [PrimeRootInfinitude.lean](PrimeRootInfinitude.lean): the exact predecessor
  test and an elementary finite-product proof of infinitely many roots.
- [PrimeRootDensity.lean](PrimeRootDensity.lean): the exact counting
  partition, a proved Chebyshev denominator bound, and relative density one
  from an explicitly stated quantitative nonroot counting bound.
- [PrimeRootSieveReduction.lean](PrimeRootSieveReduction.lean): an
  unconditional finite reduction of nonroot counting to linear-form prime
  pairs and small predecessors.

The structural bijection is `PrimeRoot × ℕ ≃ OddPrime`. The density claim
is `rootCount X / oddPrimeCount X → 1`, with real-valued division. Its Lean
endpoint currently requires `NonrootSieveCountingBound`; that proposition
is not supplied as an axiom or a proved fact. The classical uniform sieve
input still needs a formal proof. None of the new generic results requires
the fixed-record seed-primality axiom.

[PRIME_ROOT_THEOREM.md](PRIME_ROOT_THEOREM.md) gives the definitions,
theorem interfaces, proof arguments, primary analytic reference, and precise
formalization boundary. The combined native target is
`+PrimeRootWorkCheck:leanArts`.

**Combined native work pass confirmed** at source
`acd8b72d54c21756f0bad28aff9e46cda2dfb06f`: worker 11 recorded build exit 0
on 6 December 2026 at 21:01:45 UTC. The infinitude, density, and finite
reduction modules were actually compiled. All 23 axiom reports contain
only `propext`, `Classical.choice`, and `Quot.sound`; the density input
remains an explicit theorem argument. See
[PRIME_ROOT_NATIVE_RESULT.json](PRIME_ROOT_NATIVE_RESULT.json) for the exact
request, source, target, job, signatures, and retained earlier attempts.

## Selected integer and theorem

Define

\[
P=2^{136279841}-1,\qquad
Q=\operatorname{minFac}(2^P-1).
\]

The primary endpoint is

```lean
PrimeSeedAdmissibility.RECORD_SUCCESSOR_PRIME :
  Nat.Prime PrimeSeedAdmissibility.recordSuccessor
```

The source in [PrimeSeedPrimality.lean](PrimeSeedPrimality.lean) proves this
without a seed-primality premise or any custom axiom. Its argument is short:
the fixed seed exceeds one, so `mersenne recordSeed` exceeds one, and
`Nat.minFac_prime` supplies the primality of its least factor. The integer
remains symbolic throughout.

## Universal analytical GP encoding of `minFac`

The analytical package is universal in `N`; it contains no chosen Mersenne
number, record-prime specialization, progression scan, or sequential factor
search. For `N > 1`, define

\[
\Sigma_N=\{q:2\le q\le N,\ q\mid N\}.
\]

The ground state of this finite spectrum is exactly `Nat.minFac N`. The
exponential feature map and kernel are

\[
\phi_s(q)=e^{-sq},
\qquad
K_N(s,t)=\sum_{q\in\Sigma_N}\phi_s(q)\phi_t(q).
\]

The package prepares four mutually consistent analytical coordinates:

1. `K_N` is a symmetric positive-semidefinite covariance kernel because its
   finite evaluation matrices are Gram matrices.
2. The normalized variance satisfies
   \[
   e^{2s\operatorname{minFac}(N)}K_N(s,s)\longrightarrow1.
   \]
3. The zero-temperature free energy recovers the least factor:
   \[
   \operatorname{minFac}(N)
   =-\lim_{s\to\infty}\frac{1}{2s}\log K_N(s,s).
   \]
4. The Gibbs mean and logarithmic slope recover the same ground state:
   \[
   \frac{\sum_{q\in\Sigma_N}q e^{-2sq}}
        {\sum_{q\in\Sigma_N}e^{-2sq}}
   =-\frac12\frac{d}{ds}\log K_N(s,s)
   \longrightarrow\operatorname{minFac}(N).
   \]

The prepared source is split by analytical responsibility:

- [MinFacGP.lean](MinFacGP.lean): spectrum, partition function, normalized
  variance and free-energy limit;
- [MinFacGPGibbs.lean](MinFacGPGibbs.lean): first spectral moment, Gibbs
  concentration, variance derivative and logarithmic slope;
- [MinFacGPKernel.lean](MinFacGPKernel.lean): Euclidean feature realization,
  Gram matrices and positive semidefiniteness;
- [MinFacGPAnalytic.lean](MinFacGPAnalytic.lean): consolidated universal
  capstone.

The capstone is

```lean
MinFacGP.Analytic.FULL_ANALYTIC_MINFAC_ENCODING
    {N : ℕ} (hN : 1 < N) :
    MinFacGP.Analytic.FullAnalyticMinFacEncoding N
```

Its expanded form supplies covariance-kernel validity, free-energy recovery,
normalized-variance recovery, Gibbs-mean recovery and logarithmic-slope
recovery simultaneously. See
[MINFAC_GP_ENCODING.md](MINFAC_GP_ENCODING.md) for the complete theorem map,
proof architecture, quantitative remainder estimate and finite-parameter
rounding target.

The source makes no claim that evaluating the divisor partition function is
computationally cheaper than determining the original divisor spectrum.
All analytical files and work-checks are prepared source only. No native
worker has been assigned to them, so compilation and theorem-level axiom
readout remain unobserved.

## Source status

**Native work pass confirmed** for source commit
`6060a31b60d4bceaf8d4f8cbfa4425a604606b72` on the explicitly assigned
`leaner-e-11`. The full target compiled the primality and admissibility
modules, printed the theorem-level axiom reports, and recorded native build
exit `0`. See [NATIVE_WORK.md](NATIVE_WORK.md) and
[NATIVE_RESULT.json](NATIVE_RESULT.json) for the exact bindings and scope.
Final certification, database admission and a numerical prime record are
not claimed.

The native axiom report for `RECORD_SUCCESSOR_PRIME` is exactly
`[propext, Classical.choice, Quot.sound]`: no task-specific arithmetic axiom
and no `sorryAx`. The stronger fixed-seed endpoints report those same logical
axioms plus `PrimeSeedAdmissibility.RECORD_SEED_IS_PRIME`.

## Stronger result from the prime-seed input

[PrimeSeedAdmissibility.lean](PrimeSeedAdmissibility.lean) imports the
unconditional module and develops, for every prime `p >= 3`, the properties
of `q = Nat.minFac (2^p - 1)`:

\[
\operatorname{Prime}(q),\qquad
q\mid 2^p-1,\qquad
\operatorname{ord}_q(2)=p,\qquad
2p\mid q-1,\qquad
2p+1\le q\le 2^p-1.
\]

Its fixed-seed section uses exactly one task-specific axiom:

```lean
axiom RECORD_SEED_IS_PRIME : Nat.Prime recordSeed
```

That axiom is used for the stronger order, progression and growth results.
It is not needed by `RECORD_SUCCESSOR_PRIME`. The fixed-seed endpoints are:

| Declaration | Result | Task-specific input |
| --- | --- | --- |
| `RECORD_SUCCESSOR_PRIME` | `Nat.Prime Q` | None |
| `record_seed_admissible_of_prime` | All six admissibility properties | Explicit proof argument `Nat.Prime P` |
| `RECORD_SEEDED_ADMISSIBLE_PRIME` | All six admissibility properties | `RECORD_SEED_IS_PRIME` |
| `RECORD_SEEDED_LARGER_PRIME` | `Nat.Prime Q` and `P < Q` | `RECORD_SEED_IS_PRIME` |
| `RECORD_SEEDED_PRIME_CHAIN n` | Prime iterates with an exponential growth bound | `RECORD_SEED_IS_PRIME` |

The module also proves a criterion for a supplied divisor: if `p` is prime,
`p >= 3`, `1 < d < (2*p+1)^2`, and `d` divides `2^p-1`, then `d` is prime and
admissible. Those size and divisibility proofs remain explicit arguments;
the theorem does not supply or assert the existence of such a small divisor.

## Native work targets

Package directory: `attack-on-primes`.

| Target | Scope |
| --- | --- |
| `+PrimeSeedPrimalityWorkCheck:leanArts` | The unconditional prime theorem and its axiom report |
| `+PrimeSeedWorkCheck:leanArts` | Seed-primality and admissibility endpoints and their axiom reports |
| `+PrimeRootDecompositionWorkCheck:leanArts` | Unique root/depth decomposition and disjoint infinite chains |
| `+PrimeRootInfinitudeWorkCheck:leanArts` | Exact predecessor test and infinitely many roots |
| `+PrimeRootDensityWorkCheck:leanArts` | Counting partition, Chebyshev bound, and conditional density endpoints |
| `+PrimeRootSieveReductionWorkCheck:leanArts` | Unconditional finite reduction to prime pairs |
| `+PrimeRootWorkCheck:leanArts` | Combined prime-root package and theorem-level axiom reports |
| `+MinFacGPWorkCheck:leanArts` | Ground-state, normalized-variance and free-energy layer; not yet run |
| `+MinFacGPGibbsWorkCheck:leanArts` | Gibbs mean, derivatives and logarithmic slope; not yet run |
| `+MinFacGPKernelWorkCheck:leanArts` | Gram representation and covariance-kernel validity; not yet run |
| `+MinFacGPAnalyticWorkCheck:leanArts` | Consolidated universal analytical capstone; not yet run |

The package pins Lean `leanprover/lean4:v4.33.0` and mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. Compatible installed imports can
be reused by an explicitly assigned native worker according to the existing
CI workflow.

The earlier user assignment to `leaner-e-11` applied to the fixed prime-seed
work requests bound to source commit
`6060a31b60d4bceaf8d4f8cbfa4425a604606b72`. It does not authorize compilation
of the later analytical GP targets. No Lean, Lake or kernel command was run in
the assistant workspace.

A successful native work check and its matching diagnostics remain distinct
from final certification, database admission and binary publication.

## Mathematical scope

The fixed-seed theorem is about an exactly defined integer. It does not
evaluate `Q`, provide its decimal expansion, or prove that the entire
`2^P-1` is prime. The analytical GP package is a separate universal
representation theorem; it does not evaluate any selected least factor or
claim a computational speedup.

The relevant pinned mathlib APIs include `Nat.minFac_prime`,
`Nat.minFac_le_of_dvd`, finite-sum limit lemmas, real exponential and logarithm
derivatives, and `Matrix.posSemidef_gram`.
