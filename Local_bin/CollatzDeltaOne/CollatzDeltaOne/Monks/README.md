# Collatz via the progression 3i + 2

**PreLean r1 · 31 December 2026 · Conditional source candidate**

The intended theorem is `CollatzDeltaOne.Monks.main`.

```lean
theorem main (hp : CX_pos) (ha : CX_arith) :
    CollatzDensity.OrdinaryCollatz
```

The conclusion expands to `∀ n : ℕ, 0 < n → ∃ t : ℕ, CollatzDensity.ordinaryOrbit t n = 1`.
Both assumptions are explicit arguments. No new axiom declarations are used.
The arithmetic conjecture remains open. Under positive density the package
also derives its equivalence to full Collatz, so proving this estimate would
resolve the outstanding mathematical problem.

## Source and verification status

The archive adds only the Monks directory under the existing project package.
Paths are relative to the root of `randogelist/attack-on-stokes`.

| Item | Value |
|---|---|
| Source base on main | `91716ef0be65e74ab86e71660d6e0554633f8111` |
| Existing package | `Local_bin/CollatzDeltaOne` |
| New module | `CollatzDeltaOne.Monks.main` |
| Module build target | `+CollatzDeltaOne.Monks.main:leanArts` |
| Entry file inside that package | `CollatzDeltaOne/Monks/main.lean` |
| Existing toolchain | `leanprover/lean4:v4.33.0` |
| Existing mathlib dependency | `NativeMathlib433` from the package configuration |
| Verification | Static source review only. No worker submission or Lean result. |

The base commit identifies the imported source. It does not contain these new
files. The package's existing `CollatzDeltaOne.+` glob covers the new modules.
The only direct import outside this addition is `CollatzDeltaOne.Spine.Statement`.
It supplies Mathlib and the project's existing Collatz definitions and lemmas.
The archive contains no replacement project configuration, binaries or cache.

The entry file includes four axiom-report directives for future native checking.
They have not run. The two conjectures are binders in the theorem type, so an
axiom report alone cannot certify that either conjecture has been proved.

## The two hypotheses

**CX_pos** is an abbreviation for the unchanged project proposition
`CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY`. The fraction of starts
in [1,X] whose ordinary orbits reach 1 tends to some δ in (0,1].
The existing count uses the exclusive bound X+1. The proof uses only a
positive lower density, as the separate theorem `of_lower` records.

**CX_arith** is the proposed single arithmetic input for this revision.
For a finite ordinary deadline T write

    S = { i < N | 3i+2 has reached 1 by time T }.
    B(h) = { i ∈ S | i+qh ∈ S for at least one q in {1,…,J} }.

Count distinct left indices. A given index contributes at most once.
For a second deadline R ≥ T let E(J,N,T,R) be the set of positive integers h
satisfying all of the following tests.

- 3 does not divide h and Jh ≤ N.
- J |B(h)| ≥ N.
- The ordinary orbit starting at h has no hit of 1 through R.

The last test concerns h itself. The first list uses the progression terms
3i+2. Both time cutoffs include time zero. All these counts are finite.

    For every J,k ≥ 1 and every m₀ ≥ 0 there is an m ≥ m₀ such that
    for every T ≥ 0 there is R ≥ T with
                    k |E(J,16^m,T,R)| < 2^m.

Equivalently the allowance is below N^(1/4)/k at the chosen scale. The
scale can depend on J,k,m₀ and must work for all T. The response R can
depend on T. The arithmetic assumption does not fix a convergence rate.
A single successful numerical test does not establish these quantifiers.

## Derivation

1. **Positive density on the progression.** Extract a reciprocal integer
   lower bound from CX_pos. The existing dyadic count lemma supplies positive
   lower density on odd starts. Map each successful odd n to i = n/2 using
   integer division. This injection preserves success since the shortcut
   image of 2i+1 is 3i+2. A finite maximum of hitting times supplies c ≥ 1
   and, for every sufficiently large N, a deadline T with N ≤ c |S|.

2. **Differences.** Set J = 4c. For h with Jh ≤ N, the J translates of
   S minus B(h) by 0,h,…,(J−1)h are disjoint inside [0,2N). A collision
   would give a forward partner to an index outside B(h). Thus
   J (|S|−|B(h)|) ≤ 2N. Since J |S| ≥ 4N, every such h has J |B(h)| ≥ N.

3. **Two distinct predecessors per parent.** Let H be the shortcut map.
   For a positive parent n = 9v+r prime to 3, one child is 16n. Another
   is 48v+b from the table. Both return to n after four H steps.
   The second child is positive, smaller than 16n and prime to 3.

   | r | 1 | 2 | 4 | 5 | 7 | 8 |
   |---|---|---|---|---|---|---|
   | b | 4 | 8 | 20 | 26 | 37 | 40 |

   Four shortcut steps recover the parent uniquely. The branches of two
   different parents cannot collide. If n fails, both children fail.
   By induction there are at least 2^r distinct failures prime to 3
   through 16^r n at each depth r. Only distinctness at one depth is used.

4. **Contradiction.** Suppose a progression term n fails. It is prime to 3.
   Choose u with Jn ≤ 16^u and take k = 2^u. Select a scale m ≥ u from
   CX_arith large enough for the positive-density bound. At N = 16^m
   choose T by step 1 and then R by CX_arith. At depth m−u all the
   descendants in step 3 have Jh ≤ N. Step 2 places every one in E at
   every R. It follows that 2^u |E| ≥ 2^m, contradicting the strict bound.

5. **Full conclusion.** Every term 3i+2 succeeds. Every odd positive
   start has this shortcut image. Strong induction removes powers of
   two and gives ordinary Collatz for all positive integers.

6. **Converse and gap test.** Under full Collatz, a single output deadline
   can cover every positive h ≤ N, making E empty. This gives
   `arith_iff_collatz` under CX_pos. The gap conclusion of equation (29)
   of the progression note follows with g = 1. This is a consequence of
   the solved progression in the conditional proof. No merger estimate,
   predecessor-density theorem or extra gap hypothesis enters the argument.

## Module index

| Module under CollatzDeltaOne.Monks | Role |
|---|---|
| Spine.Statement | Two hypotheses and computable finite sets |
| Spine.Orbit | Deadlines, ordinary/shortcut transfer and sufficiency of 3i+2 |
| Spine.Density | Positive density to dense finite lists |
| Spine.Packing | Disjoint translates and the count of left indices |
| Spine.Residues | Six four-step identities modulo 9 |
| Spine.Tree | Distinct descendants of a failed start |
| Spine.Contradiction | Exception lower bound, progression proof and converse |
| Spine.Certificates | Finite certificate and WX01 witness readout |
| main | Ordinary, shortcut, gap and equivalence endpoints |

The separate theorem `finite_certificate` has no CX arguments. Given
0 < J, u ≤ m, N = 16^m, J |S| ≥ 4N and 2^u |E| < 2^m, it concludes
termination for every positive n prime to 3 with Jn ≤ 16^u. Its
premises are individual finite inequalities. It supplies no witness
at an arbitrarily large scale.
