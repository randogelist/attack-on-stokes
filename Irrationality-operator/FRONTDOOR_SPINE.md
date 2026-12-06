# FRONTDOOR — assembled project-input spine

## Source endpoint and evidence boundary

This source batch assembles the fixed FRONTDOOR construction in
`Irrationality-operator` on `randogelist/attack-on-stokes/main`. Its endpoint is:

```lean
theorem NumberTheory.Frontdoor.frontdoor_of_project_axioms
    (b : ℕ) (hb : 2 ≤ b) :
    NumberTheory.Frontdoor.Statement b
```

The endpoint has a candidate proof body. The concrete admission, endpoints,
ordinary nesting, common anchor, interval localization, residual adapter,
topology adapter, and final certificate connections also have candidate
proof bodies. The interior scale balance now also has a candidate proof
from the concrete definitions. No clipping, error-summability, or balance
hypothesis remains in the displayed endpoint. The two authorized project
research axioms remain its inputs; no axiom-free FRONTDOOR closure is claimed.

The first nine target checks have matching successful native build receipts
at source `5c2d3056052d0d77d7a1bc027e351ad41638d7a1`. The first localization
check found a real-order API error; its proof has been repaired for a fresh
request. New analytic modules and the final closure still await their
matching native checks. `FRONTDOOR_ADMISSION.json` records exact evidence.
Static review is not compilation evidence. A native work pass, final
certification, database admission, and binary publication are distinct.

## The two authorized project inputs

The user's authorization to use project theorems as axioms is represented
by exactly two new research declarations in `Frontdoor/ProjectInputs.lean`:

| Formal input | Retained hypotheses | Consequences used |
|---|---|---|
| `General.AX_GENERAL_WITNESSED_FRONTIER_CORE` | Positive nested integer denominators; weights at least four, nondecreasing and tending to infinity; `2*w ≤ r` | Convergence, exact prefixes, positive residuals bounded by `2/w`, compact and perfect coding |
| `General.AX_FRONTIER_CRITICAL_MEASURE` | The same admission conditions; `0 < s < 1`; eventual positive finite critical scale balance | Positive finite `s`-dimensional Hausdorff measure |

These are newly declared formal interfaces to the on-paper project arguments
in `NUMBER_FRONTIER_General_Theorem.md` and the FRONTDOOR geometry review.
They are not historical native-checked theorem declarations. The resulting
assembly remains relative to these exact inputs until checked proofs replace
them. Neither input asserts FRONTDOOR's concrete admission or scale balance.

The anchor also reuses the existing project theorem
`IrrationalityOperator.Intermediate.B10_cubic_summable` with its base
hypothesis intact. The residual-to-irrationality adapter reuses
`IrrationalityOperator.Intermediate.E01_integer_form_soundness`.

## Concrete edge layer

| Module | Prepared content |
|---|---|
| `Definitions` | Fixed denominator, ratio, clipped weights, digits, series, endpoint families, and full target proposition |
| `DenominatorEdge` | Denominator positivity; cubic factorization and recurrence; seed identities |
| `PrefixEdge` | Exact finite-prefix clearing for arbitrary natural digit sequences |
| `AlphabetEdge` | Exponent bounds; clipping arithmetic; parameter monotonicity; endpoint alphabets under the cutoff |
| `CubicGrowthEdge` | The all-index concrete cutoff `(n+3)^2 ≤ ratio b n / 2` for every `b ≥ 2` |
| `WeightAdmissionEdge` | Monotonicity of denominators, ratios, polynomial cutoff, and clipped weights |
| `LocalizationEdge` | The initial integer residual places the value strictly between `1/(b+1)` and `1/b` |
| `GeneralSystem` | Exact generic input data, admission, residual/topology conclusions, and critical-balance predicate |
| `ConcreteSystem` | Identification of the generic system with FRONTDOOR, including integer prefix casts, counts, and widths |

The finite-prefix edge proves

\[
q_n\left(\frac{p_0}{q_0}+\sum_{j<n}\frac{c_j}{q_{j+1}}\right)=P_n,
\qquad P_{n+1}=r_nP_n+c_n.
\]

The code uses zero-based digit and weight indices: `c n` and `weight b s n`
are the paper's `c_(n+1)` and `w_(n+1)`. A prefix at `n` contains exactly
`n` variable digits. The denominator `q_n` keeps its paper index.

## Bridge layer

| Module | Inputs connected | Prepared output |
|---|---|---|
| `ConcreteAdmission` | Concrete growth, clipping, and index monotonicity | Every generic admission field for `cubicSystem b s` |
| `AnchorBridge` | Existing B10 summability and the new seed identity | `value b (fun _ => 1) = alpha b` |
| `ResidualBridge` | Admitted cubic system, generic core, cutoff, finite localization | Positive residual at every index bounded by `2/(n+3)^2`, plus the exact reciprocal interval |
| `ArithmeticClosure` | Arithmetic certificate and existing E01 integer-form theorem | Endpoint families, ordinary inclusion, common member, and irrationality |
| `DimensionClosure` | Interior positive finite measure and ordinary inclusion | All dimensions, including both endpoints, and strict nesting |
| `PerfectCardinality` | Perfectness and the explicit common member | Continuum cardinality |
| `Assembly` | Arithmetic, topology, and measure certificates | Complete FRONTDOOR proposition |
| `ProjectAssembly` | Concrete adapters and the two project inputs | The original receiving theorem, retaining the scale-balance argument |
| `ConcreteScaleBalance` | Concrete count and width estimates | The required balance for every admitted base and interior parameter |
| `ProjectClosure` | The receiving theorem and concrete balance | The full statement with only `b` and `2 ≤ b` explicit, relative to the two research axioms |

The current proof reaches irrationality through the explicit residual and
the existing integer-form soundness theorem. Its concrete residual is

\[
0<q_nX-P_n\le\frac{2}{(n+3)^2}.
\]

## Concrete analytic proof chain

The new source proves, for every admitted base and interior parameter,

\[
0<c_{b,s}\le N_nD_n^s\le C_{b,s}<\infty
\quad\text{for all sufficiently large }n,
\]

where the actual definitions are

\[
N_n=\prod_{j<n}\left\lfloor\frac{r_j}{w_j}\right\rfloor,
\qquad D_n=\frac{2}{w_nq_n},
\qquad a(s)=\frac{2(1-s)}{1+2s}.
\]

The candidate proof establishes eventual interior unclipping
`w_n = ceil(q_n ^ a(s))`, controls the summable logarithmic rounding errors,
and obtains

\[
N_n\asymp q_n^{1-a(s)/2},\qquad
D_n\asymp q_n^{-(1+a(s))},\qquad
1-\frac{a(s)}2=s(1+a(s)).
\]

The modules supplying those arguments are:

| Module | Result |
|---|---|
| `GeometricGrowthEdge` | Every positive inverse denominator power is summable, including any fixed polynomial weight |
| `ClippingCriterionEdge` | Concrete polynomial and subquadratic real-power bounds force the natural ceiling into the clipped alphabet |
| `InteriorWeightEdge` | Active-ceiling weight and width comparisons |
| `EventualClippingEdge` | Both clipping inequalities eventually hold for every interior parameter |
| `CountingEdge` | Exact finite count identities and the normalized logarithmic count transfer |
| `CubicLogErrorEdge` | The denominator logarithmic error is bounded by `6/q_n` and is summable |
| `RoundingErrorEdge` | The ceiling and digit-floor logarithmic errors have summable inverse-power bounds |
| `ScaleBalanceEdge` | The exponent identity converts the count and width comparisons into critical balance |
| `ScaleLimitEdge` and `ConcreteScaleLimit` | The actual cylinder quantity converges to an explicit finite positive limit |

The quantitative strengthening is

\[
N_nD_n^s\longrightarrow
\exp\bigl(\operatorname{countLogConstant}(b,s)+s\log2\bigr)>0.
\]

The scale and error proofs invoke neither research axiom. Their native
verification remains pending. They supply the original scale-balance
argument without introducing a third research axiom. The assembled full
FRONTDOOR statement still depends on the two authorized generic inputs.

## Native admission order

The first independent edge targets have passed actual native compilation:

| Assigned worker | Target |
|---|---|
| `leaner-e-05` | `+Frontdoor.PrefixEdge:leanArts` |
| `leaner-e-09` | `+Frontdoor.AlphabetEdge:leanArts` |

Those receipts bind source `5c2d3056052d0d77d7a1bc027e351ad41638d7a1`.
Seven subsequent edge targets passed at that same source; localization is
being repaired. The ordinary private `randogelist/test` request route
supplies immutable request IDs for further checks. Publication acknowledgment
establishes SUBMITTED only. Queue, execution, and result states require
their own matching observations.

Remaining edge checks precede dependent bridge checks. A bridge check may
be submitted only after its dependency evidence is available. The marker
`!=!` is reserved for a matching successful bridge build; this source batch
does not assert such a result. There is no CI/GitHub state polling.

## Foundation and source integration

- Package: `Irrationality-operator`.
- Lean: `leanprover/lean4:v4.33.0`.
- Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.
- Reuse the package's existing locked manifest and compatible native E: cache.
- Provider authority retained: `286f544daf68c3dbb0aba5f3493f105d92157d78`.
- The `Frontdoor` library registration adds the new modules. The existing
  package default target and dependency pins are preserved.
- Preparation and review used source reads and static inspection only.
  No assistant-local Lean, Lake, kernel audit, or explicit hashing was run.
