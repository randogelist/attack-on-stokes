# Zeta(3): asymptotic spine and intermediate admission

Branch: main. Target: B-Tier. Date: 2026-12-06.
Assigned native workers: E3 and E4.
Provider observation: `286f544daf68c3dbb0aba5f3493f105d92157d78`.

**Completed scope: four independent edges and five bridges have matching
native work evidence on both assigned workers.** The edge loop completed
before bridge construction. B3 and B5 were constructed only after B1
had its own matching dual pass.

**Open scope: the independent irrationality proof.** An arithmetic edge
for the actual reciprocal-cube moments is still missing. No final
certification, database admission, production dual admission, or
theorem-binary publication is claimed.

The `!=!` markers below report completion of the named intermediate
bridges only. A successful module inside an otherwise failed joint
batch is recorded with that exact scope; it does not turn the joint
exit into a pass.

## 1. Independent edge loop

| ID | Module | Accepted output |
|---|---|---|
| E1 | `Zeta3ErrorEnvelopeEdge` | `0 < 1-n^4*(zeta(3)-r_n) < 6/n`, for n>=1 |
| E2 | `Zeta3AsymptoticSqueezeEdge` | Generic deficit-to-limit transfer and unscaled error convergence |
| E3 | `Zeta3RichardsonEdge` | Exact quartic cancellation and positive quintic correction |
| E4 | `Zeta3ChristoffelEdge` | Inverse moment column and all-ones quadratic form for every X>r_n |

Target: `+OddZetaConditional.Zeta3AsymptoticEdgesWorkCheck:leanArts`.

Accepted source: `eb5d89e1f9e5a1e9c5839eae8377284dda61b26d`.
The actual root remains `determinantRoot 3 n`; no finite certificate
or arithmetic cofinality input is used by these edges.

[Exact edge receipt](ZETA3_ASYMPTOTIC_EDGES_DUAL_NATIVE_PASS.json).

## 2. First bridge loop

| Bridge | Previously existing prerequisites | Accepted conclusion |
|---|---|---|
| B1 `!=!` | E1 and E2 | `n^4*(zeta(3)-r_n) -> 1`; `r_n -> zeta(3)` |
| B2 `!=!` | E1 and E3 | Rational `s_n=(16*r_(2n)-r_n)/15-1/(5*n^5)` satisfies `0<zeta(3)-s_n<3/(5*n^5)` |
| B4 `!=!` | E1 and pinned Mathlib rational-denominator theorems | `u_n=r_n+1/n^4` satisfies `0<u_n-zeta(3)<6/n^5` and `den(u_n) divides lcm(den(r_n),n^4)` |

All finite inequalities require n>=1. B2 retains both actual roots;
B4 uses just one root. The denominator estimate is a divisibility bound,
not the small-denominator theorem needed for irrationality.

Target: `+OddZetaConditional.Zeta3AsymptoticBridgesWorkCheck:leanArts`.

Accepted source: `29a745fa6e566500739f54168bb78cd4c0466b29`.
The existing Mathlib prerequisites for B4 were displayed in its work-check
before the new combined actual-root specification.

[Exact first-bridge receipt](ZETA3_ASYMPTOTIC_BRIDGES_DUAL_NATIVE_PASS.json).

## 3. Continue only after B1 exists and passes

| Bridge | Previously existing prerequisites | Accepted conclusion |
|---|---|---|
| B3 `!=!` | E4 and accepted B1 | `K_n=1/(zeta(3)-r_n)` for every n, and `K_n/n^4 -> 1` |
| B5 `!=!` | Accepted B1 and pinned cofinality/composition lemmas | `n^4*(r_(2*n)-r_n) -> 15/16` |

Here K_n is the actual all-ones inverse quadratic form of the positive
moment matrix M_n(zeta(3)). B5 includes the exact all-order identity

    n^4*(r_(2*n)-r_n) = scaledError(n) - scaledError(2*n)/16.

It is a dyadic block statement. It does not assert an asymptotic
for each individual consecutive-root increment.

Target: `+OddZetaConditional.Zeta3StructuralAsymptoticWorkCheck:leanArts`.

Accepted source: `45c96ad6c69c979a10499d48ab19f73d9d4e2f7a`.

[Exact structural-bridge receipt](ZETA3_STRUCTURAL_ASYMPTOTIC_DUAL_NATIVE_PASS.json).

## 4. Dependency map

```mermaid
flowchart TD
    E1["E1: actual error envelope"] --> B1["B1: quartic error limit"]
    E2["E2: generic limit transfer"] --> B1
    E1 --> B2["B2: Richardson correction"]
    E3["E3: cancellation algebra"] --> B2
    E1 --> B4["B4: one-root compensation"]
    R["Existing rational lemmas"] --> B4
    B1 --> B3["B3: kernel growth"]
    E4["E4: inverse moment identity"] --> B3
    B1 --> B5["B5: dyadic block limit"]
```

[Machine-readable dependency and admission map](ZETA3_ASYMPTOTIC_ADMISSION_SPINE.json).

The imported library lemmas already exist in the exact pinned foundation.
The finite cofinality proof for the natural doubling map is part of B5's
ordinary proof body, not an external research hypothesis.

## 5. Matching native observations

All runs below have attempt 1 and matching terminal build exit 0 on both
assigned workers.

| Scope | Run | E3 job | E4 job |
|---|---|---|---|
| Four edges | 47658038876 | [146108994887](https://github.com/randogelist/test/actions/runs/47658038876/job/146108994887) | [146108994936](https://github.com/randogelist/test/actions/runs/47658038876/job/146108994936) |
| B1, B2, B4 | 47659734140 | [146114345646](https://github.com/randogelist/test/actions/runs/47659734140/job/146114345646) | [146114345666](https://github.com/randogelist/test/actions/runs/47659734140/job/146114345666) |
| B3, B5 | 47660571033 | [146116966865](https://github.com/randogelist/test/actions/runs/47660571033/job/146116966865) | [146116966907](https://github.com/randogelist/test/actions/runs/47660571033/job/146116966907) |

All reported project declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`. Proof sources contain no new
research axiom, `sorry`, or `native_decide`. No local Lean, Lake,
kernel execution, explicit hashing, or CI polling was used.

Foundation: Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`, with the existing locked
transitive dependencies. Compiled outputs remain on the native E workers.

### Retained failed batches and repairs

The first edge batch at `b99a5609705b29ed1a51ceeec735892ad420c31e`
built E1 and E3 on both workers, but the joint target exited 1 because
two E2 lambda binders needed explicit natural-number types.
[Retained diagnostics](ZETA3_ASYMPTOTIC_EDGES_NATIVE_R1.json).

The first bridge batch at `3d06daeeaa17d7762eda4a28de8bf359298521c7`
built B2 and all five of its diagnostic exports on both workers, but
the joint target exited 1 in final transfer steps of B1 and B4.
The scoped B2 `!=!` signal was emitted for those matching successful
modules. Explicit definitional conversion and a local denominator rewrite
repaired B1 and B4; successful B2 source was retained unchanged.
[Retained diagnostics](ZETA3_ASYMPTOTIC_BRIDGES_NATIVE_R1.json).

Missing or failed observations were never promoted to successful
prerequisite gates. Each repair used a fresh immutable request.

## 6. Global structure and the remaining arithmetic edge

The [global orthogonal-polynomial derivation](ZETA3_GLOBAL_ORTHOGONAL_ASYMPTOTIC_SPINE.md)
records the larger structural chain: the two Christoffel minima,
the reflected error rate, monic norm scale, Hankel determinant scale,
endpoint evaluation growth, and natural unreduced-height obstructions.
Its measure-level and height results remain paper-derived unless
explicitly covered by the native receipts above.

The [arithmetic gap assessment](ZETA3_GLOBAL_ARITHMETIC_GAP.md) identifies
the exact missing alternatives:

- a proved cofinal shifted certificate for the actual reciprocal-cube roots;
- for the original reduced-form route, an unbounded subsequence with
  reduced denominator o(n^4), equivalently sufficiently strong gcd cancellation;
- for the reflected family, a reduced-denominator exponential rate small
  enough to beat its proved error rate.

The assessment constructs an explicit rational polynomial-measure model
with the same general asymptotic scales, mass normalization, 3/4 mass
ratio, both Christoffel readouts, and strict beta enclosure. It does
not have the actual reciprocal-cube moments. This separates the accepted
real asymptotic structure from the cube-specific arithmetic edge still
needed for irrationality.

**That arithmetic edge has no proof or completion signal in this batch.**
