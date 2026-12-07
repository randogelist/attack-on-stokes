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

## Analytical GP encoding of `minFac`

[MinFacGP.lean](MinFacGP.lean) is universal in `N`; it contains no chosen
Mersenne number or record-prime specialization. For `N > 1`, define

\[
\Sigma_N=\{q:2\le q\le N,\ q\mid N\}.
\]

The module proves that `Nat.minFac N` is exactly the ground state of this
finite spectrum. It then defines the exponential feature map and Gram kernel

\[
\phi_s(q)=e^{-sq},
\qquad
K_N(s,t)=\sum_{q\in\Sigma_N}\phi_s(q)\phi_t(q)
         =\sum_{q\in\Sigma_N}e^{-(s+t)q}.
\]

The diagonal

\[
V_N(s)=K_N(s,s)=\sum_{q\in\Sigma_N}e^{-2sq}
\]

is the divisor partition function. The analytical recovery identity is

\[
\boxed{
\operatorname{minFac}(N)
=-\lim_{s\to\infty}\frac{1}{2s}\log K_N(s,s).}
\]

Factoring out the ground-state term gives the quantitative estimate

\[
\operatorname{minFac}(N)-\frac{\log|\Sigma_N|}{2s}
\le
-\frac{\log K_N(s,s)}{2s}
\le
\operatorname{minFac}(N).
\]

In particular, for `s > log N`, the ceiling of the middle expression is
exactly `Nat.minFac N`. See
[MINFAC_GP_ENCODING.md](MINFAC_GP_ENCODING.md) for the positive-kernel proof,
normalized-variance limit, free-energy identity, log-slope identity and exact
finite-parameter rounding formula.

The Lean source currently proves the generic spectrum/ground-state theorem,
the finite feature-factorization, symmetry, nonnegativity and Laplace forms.
The normalized-variance and free-energy limits are named proposition
interfaces with their complete B-Tier squeeze proof recorded in the document.
No claim of reduced divisor-evaluation cost is made.

`MinFacGP.lean` and `MinFacGPWorkCheck.lean` are prepared source only. No native
worker has been assigned to this target, so no compilation or theorem-level
axiom readout is claimed for the analytical GP module yet.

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
| `+MinFacGPWorkCheck:leanArts` | Generic divisor spectrum, Gram/Laplace identities and analytical target interfaces; not yet run |

The package pins Lean `leanprover/lean4:v4.33.0` and mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. Its dependency manifest retains the
exact dependency revisions from `PriorityBase/CanonicalIdentities` and
changes only the package name. Compatible installed imports can be reused by
the native worker according to the existing CI workflow.

The user assigned `leaner-e-11`. Both immutable requests bind source
commit `6060a31b60d4bceaf8d4f8cbfa4425a604606b72`, package and target through
[CI_WORKFLOW.md](../CI_WORKFLOW.md). The full work target has a matching
successful native result; the separate minimal request's terminal result
has not been observed. No Lean, Lake or kernel commands were run in the assistant workspace.

A successful native work check and its matching diagnostics remain distinct
from final certification, database admission and binary publication.

## Mathematical scope

This is a theorem about an exactly defined integer. It does not evaluate
`Q`, provide its decimal expansion, or prove that the entire `2^P-1` is prime.
The larger-prime conclusion uses the seed-primality input; the primality of
the selected factor itself does not.

The relevant pinned mathlib APIs are
[`Nat.minFac_prime`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Data/Nat/Prime/Defs.lean),
[`one_lt_mersenne` and `mersenne_le_mersenne`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/LucasLehmer.lean),
[`orderOf_eq_prime`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/OrderOfElement.lean)
and
[`ZMod.orderOf_dvd_card_sub_one`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/FieldTheory/Finite/Basic.lean).
