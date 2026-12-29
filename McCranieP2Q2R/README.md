# McCranie P2Q2R · BX28–BX31 · PreLean r1

The public module is `McCranieP2Q2R.main`. All declarations below live in the
namespace `McCranieP2Q2R`. The library root `McCranieP2Q2R.lean` imports it.

```lean
theorem main (cx : CX_P2Q2R_DIVISOR_COMPOSITE) : P2Q2R_EXCLUSION
theorem exclusion_iff_divisor_composite :
    P2Q2R_EXCLUSION ↔ CX_P2Q2R_DIVISOR_COMPOSITE
```

The scope is n = p²q²r for distinct primes p < q and r, with odd k > 1.
The prime r can be smaller than p, between p and q, or larger than q.
Other exponent patterns in McCranie's conjecture are outside the statement.
The expanded theorem `exclude_p2q2r` uses the proper-divisor sum directly.

## Mathematical input

For primes 5 ≤ p < q, write N = p²q², S = (p²+p+1)(q²+q+1),
E = S−N, F = S−1, H = NF+E. Assume gcd(N,S) = 1. Candidates are
positive divisors d of H with d+3E ≤ N and d+E ≡ N modulo 2E.
Set K = (N−d)/E and R = (H/d−F)/E using natural arithmetic.

The CX says that every candidate with gcd(R,N) = 1 has R = ab for
some a,b ≥ 2. It is defined as a proposition. The forward theorem takes it
as an argument. The converse explains why proving this CX would settle
exactly this shape. The truth of the CX remains open.

## Source and dependencies

| Module under Spine | Main declarations | Local dependencies |
| --- | --- | --- |
| Definitions | Admissible, candidates, K, R, D, Balance, FactorData, both endpoint definitions | None |
| BX28 | BX28, BX28_exact, BX28_reverse, BX28_equiv, FactorData.quotient | Definitions |
| BX29 | BX29_triple, BX29_large_lower, BX29 | BX28 |
| BX30 | proper_sum, hyperperfect_iff_balance, BX30_forward, BX30_reverse, BX30 | BX28 |
| BX30Corollaries | mem_solutionPairs, BX30_count, BX30_mod12 | BX29, BX30 |
| BX31 | BX31_forward, BX31_reverse, BX31 | BX30 |

BX28 gives the exact two-way reconstruction before testing primality.
BX29 uses the alternating product of the three differences. If the step
is M and the gaps are Mu and Mv, cancellation of M³ gives
abc ∣ Huv(u+v). A single candidate supplies E < N from its size test.
Together these yield 4a < p³ for the least of three ordered candidates.
For q ≥ p² every candidate satisfies p³ ≤ d.

BX30Corollaries transfers the bounds of three and two to the actual solution
pairs (k,r). It also derives R ≡ 1 modulo 12 for a prime candidate. The
conditional exclusion itself uses BX28, BX30 and BX31. It requires neither
the counting estimates nor a finite search.

## Reproducibility and status

- B-Tier source — McCranie_P2Q2R_B-TIER.txt, equations (65)–(74).
- The local IsHyperperfect body matches [Formal Conjectures, HyperperfectNumber.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/HyperperfectNumber.lean#L51).
  No theorem from that repository is imported.
- Lean 4.33.0 and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
  The manifest pins Mathlib and its eight inherited Git dependencies.
- Workflow reference — randogelist/workflows-paradise at d6e45427d42404ef1dc0b6e3962c917522965e30.
- The companion standalone file combines the module bodies in dependency
  order. Use it separately from the package to avoid duplicate declarations.
- Static preparation only. No Lean or Lake execution, CI submission, worker
  result or kernel verification. The supplied proof scripts await compilation.
