# Zeta(3): analytic integration and the remaining arithmetic closure

Active scope: the independent determinant route to irrationality of the
actual zeta(3). The broader project goal and pinned foundation are unchanged.
The user assigns native workers leaner-e-03 and leaner-e-04 for this work.

**Observed outcome: both assigned workers finished the complete analytic
work target with build exit 0 at source
`546af6e9f3321f79d996a0de4e71e41eded00e26`. The independent irrationality
proof remains unclosed because CofinalShiftedCertificate is not proved.**

## Latest continuation: asymptotic spine

Four independent edges and five bridges now have matching native passes
on assigned workers 3 and 4, with prerequisite acceptance before each
bridge construction. See [the complete asymptotic spine](ZETA3_ASYMPTOTIC_SPINE.md)
and its [machine-readable admission map](ZETA3_ASYMPTOTIC_ADMISSION_SPINE.json).
The new conclusions include the exact quartic error limit, quintic rational
corrections, inverse-moment kernel growth, and the dyadic block limit.
The [global arithmetic assessment](ZETA3_GLOBAL_ARITHMETIC_GAP.md) keeps the
unproved cube-specific cancellation/residue edge explicit. Irrationality
remains unclosed. The earlier analytic evidence below retains its exact
historical scope.

## Exact closure boundary

The finite beta optimizer and completion supply AllOrderBetaAdmission.
Their integration has now passed both native work checks. It proves the
strict actual-root enclosure without a research hypothesis: for every n>=1,

\[
\frac{1}{(n+1)^2(n+2)^2}<\zeta(3)-r_n<\frac{1}{n^2(n+1)^2}.
\]

The final receiving theorem retains exactly CofinalShiftedCertificate:

    forall N, exists k n, N <= k and 1 <= n and
      shiftedDeterminantCheck k n = true.

This arithmetic proposition is not supplied by the analytic source or by
a native work pass. It must be proved for the actual reciprocal-cube roots.

## Observed first beta batch

Source: 661db60e1637170db9b9af703d0451f5eb1eb8a8.
Scheduler: b8c27f6844ecb10b25b6b563b31e40a777de7043.
Run: 47652048682, attempt 1.

| Worker | Target | Observed result |
|---|---|---|
| leaner-e-10 | Zeta3BetaAdmission | Built BetaMinimum and RationalInterval; finished build exit 1 in three other modules |
| leaner-e-11 | Zeta3DualCertificate | Built RationalInterval; finished build exit 1 in DualCertificate |

Exact bindings, terminal events and diagnostics are retained in
[ZETA3_BETA_NATIVE_R1.json](ZETA3_BETA_NATIVE_R1.json).

The scoped repairs addressed the reported polynomial constant normalization,
rational-to-real row cast, redundant tactics after closed seed goals,
local remainder unfolding, and the natural-square inequality. Successfully
built module bodies were preserved. The new-source pass below has its own
exact matching evidence.

## Dual native work result

Both assigned workers received the same source revision and target:

    package: attack-on-zeta
    target: +OddZetaConditional.Zeta3AnalyticWorkCheck:leanArts

The target imports Zeta3BetaAdmission and reports types and axiom dependencies
for the constructed beta optimizer, beta dual slack, all-order admission,
strict determinant enclosure, and conditional irrationality receiver.
These are native theorem-dependency diagnostics, not the separate final
certification, database admission, or publication protocol.

The source revision was `546af6e9f3321f79d996a0de4e71e41eded00e26`.
Scheduler publication was `9c39df48d5565f4df9e030fdcce2e7d267509c60` in
randogelist/test. The exact immutable request files were read back before
the observed native result. Both jobs belong to run `47653416540`, attempt 1.

| Assigned worker | Immutable request | Native job | Terminal result |
|---|---|---|---|
| leaner-e-03 | zeta3-analytic-work-546af6e9-e03-r1 | [146094375058](https://github.com/randogelist/test/actions/runs/47653416540/job/146094375058) | FINISHED, phase build, exit 0 |
| leaner-e-04 | zeta3-analytic-work-546af6e9-e04-r1 | [146094375059](https://github.com/randogelist/test/actions/runs/47653416540/job/146094375059) | FINISHED, phase build, exit 0 |

Each log records twelve actual module builds for this integration. The
larger Lake job total includes compatible cached dependencies and is not
a count of fresh compilations. The unchanged foundation is Lean 4.33.0
and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.

Each of these five inspected declarations reports exactly
`[propext, Classical.choice, Quot.sound]` on each worker:

- Zeta3BetaOptimizer.beta_optimizer_exists;
- Zeta3BetaMinimum.beta_dual_slack_posSemidef;
- Zeta3BetaAdmission.allOrderBetaAdmission;
- Zeta3BetaAdmission.strictDeterminantEnclosure;
- Zeta3BetaAdmission.ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE.

No sorryAx or custom research axiom appears in those reported dependencies.
The beta dual slack theorem has explicit finite vector equations supplied
by the optimizer. The final receiver has the explicit research argument
`G : CofinalShiftedCertificate`. A dependency listing does not remove a
theorem argument. The full bindings, terminal events, build records and
diagnostics are retained in
[ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json).

No assistant-local Lean/Lake/kernel execution, explicit hashing, or
CI/GitHub polling was used. This native work result is not final
certification, database admission, or a published binary. The provider pin,
toolchain, dependency pins, and broader project goal are unchanged.

## Arithmetic investigation

The remaining work concerns the residues of the actual determinant
numerators and denominators, including the integer cofactor construction
and its discrete Wronskian identity. A shrinking rejection band alone is
insufficient: the rational countermodel in
[the optimizer record](ZETA3_BETA_OPTIMIZER_B_TIER.md) has the same strict
analytic bounds and fails every sound factorial certificate after its
denominator is cleared. Consequently any proposed completion must identify
and prove the additional reciprocal-cube arithmetic it uses.

### Published baseline and a proved clearing obstruction

The [complete arithmetic note](ZETA3_ARITHMETIC_BASELINE_AND_BARRIERS.md)
contains a finite signed-Pascal basis change proving that the existing
roots are exactly Ferguson's Hankel approximants, with index shift
`r_n=P_(n-1)/Q_(n-1)`. This applies to every integer weight at least 2,
including weights 3 and 5. The approximating sequence therefore has a
published baseline; the finite beta construction and native evidence do
not establish novelty of the roots or an independent irrationality proof.

For any integer reciprocal-cube annihilator p with sum S>0, write
`L_n=lcm(1,...,n)` and `B=sum_i p_i H_i^(3)`. The unshortened integer form is

\[
J_n=L_n^3(S\zeta(3)-B).
\]

The analytic lower bound and three consecutive factors in the LCM imply

\[
J_n>\frac{3}{1600}n^5>1\qquad(n\ge4).
\]

This rules out standard unshortened LCM clearing as a way to make these
forms tend to zero. It does not rule out additional cancellation or the
shifted factorial certificates.

For a primitive annihilator, write B=b/t in lowest terms and g=gcd(b,S).
The reduced root denominator is exactly `v=tS/g`. Since
`n^4(zeta(3)-r_n)` tends to 1, the direct small-positive-linear-form route
using these unshifted roots requires and is equivalent to
`liminf v_n/n^4=0`. This is not a necessary condition for shifted factorial
admission. The note also proves `(L_(2n)/L_n)^3` divides the leading
annihilator coefficient and explains why that constraint does not bound
the needed reduced denominator or selected residue.

### Exact finite witnesses

The exact rational search covered every root of order 1 through 80 and
factorial indices 1 through 30. The first passing orders were:

| Factorial index k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| First passing order n | 1 | 1 | 2 | 3 | 3 | 5 | 7 | 17 | 17 | 36 |

The stored computation has no passing witness for k=11 or k=12 through
n=80. For k>=13, the necessary interval-width condition excludes this
order range. Neither bounded observation addresses all larger orders.

[The exact witness data](ZETA3_ARITHMETIC_WITNESSES.json) stores reduced
roots, shifted remainders and integer margins for the first witnesses,
alongside compact metadata for the full range. The
[stdlib probe](tools/zeta3_determinant_probe.py) uses fraction-free rational
Gram elimination. Independent normalized-annihilator solves at orders
5, 7, 17 and 36 matched its roots and checked every defining equation.
This is exact finite Python evidence, not newly formalized Lean evidence.
No numerical zeta value or known irrationality theorem enters these checks.

### Sharper analytic paper results

The [square-energy note](ZETA3_SQUARE_ENERGY_REFINEMENT_NOTE.md) derives
strict rational refinements with the same determinant roots. Its upper
endpoint is explicitly

\[
U_n^{\rm sq}=\frac{3n^2+n-1}{3n^3(n+1)^3}.
\]

The associated square interval has width W satisfying

\[
\frac1{48n^5}<W<\frac4{n^5}.
\]

This proves a constant improvement but no power improvement for that
specific interval. A further positive rational subtraction gives another
upper endpoint, and a finite-cutoff hierarchy can refine individual checks.
These are reviewed paper proofs and exact finite computations, not additional
Lean declarations covered by the native pass. They do not prove cofinality.

## Remaining mathematical obligation

The analytic construction and its native integration are complete at the
recorded revision. The remaining requirement is an independent theorem
forcing the actual shifted factorial residues to pass cofinally. None of
the finite witnesses, determinant positivity, sharper widths, coefficient
divisibilities or dependency diagnostics supplies that theorem. The work
therefore remains B-Tier with a dual native analytic work pass and an open
arithmetic admission.
