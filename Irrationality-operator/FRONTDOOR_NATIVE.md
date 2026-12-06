# FRONTDOOR — native proof and construction

## Endpoint and evidence

**Status: native FRONTDOOR work-check closure observed.**

Compiled source: `0ccf9f5b1a18d5a4b221d79dff5b31f9f96490e6`. The [final native work check](https://github.com/randogelist/test/actions/runs/47700591045/job/146243562511) finished with exit code 0. Its transitive axiom output contains only `propext`, `Classical.choice`, and `Quot.sound` for all six inspected declarations, including the primary theorem and its legacy alias. Neither historical research axiom nor `sorryAx` occurs in those dependencies.

The primary theorem is in [ProjectAssembly.lean](Frontdoor/ProjectAssembly.lean):

```lean
theorem NumberTheory.Frontdoor.frontdoor_native
    (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
```

The historical `frontdoor_of_project_axioms` name is retained as an alias
to this endpoint. The actual proof supplies the arithmetic, topology, and
critical-measure certificates from the concrete construction. It makes no
call to either historical research axiom. Matching native work results and
the final transitive theorem-axiom inspection are recorded separately in
[FRONTDOOR_ADMISSION.json](FRONTDOOR_ADMISSION.json).

The source foundation is Lean `leanprover/lean4:v4.33.0` and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. The retained provider pin is
`286f544daf68c3dbb0aba5f3493f105d92157d78`. Work checks run only on the
assigned native workers `leaner-e-05` and `leaner-e-09`.

## Exact theorem

For every natural base \(b\ge2\), the explicitly defined families satisfy

\[
H_{b,0}=T_b,\qquad H_{b,1}=H_b,
\]

\[
H_{b,s}\subsetneq H_{b,t}\qquad(0\le s<t\le1),
\]

and, for every real \(s\in[0,1]\),

\[
\alpha_b\in H_{b,s}\subset
\left(\frac1{b+1},\frac1b\right)\setminus\mathbb Q,
\qquad |H_{b,s}|=2^{\aleph_0},\qquad \dim_H H_{b,s}=s.
\]

Every \(H_{b,s}\) is compact and perfect. For the interior parameters,

\[
0<\mathcal H^s(H_{b,s})<\infty\qquad(0<s<1).
\]

The Lean structure [Statement](Frontdoor/Definitions.lean) keeps all these
quantifiers explicit. Its dimension equality uses `ENNReal.ofReal s`;
its measure exponent is the real number `s`. The endpoint families and
common anchor are defined independently, so their identities are proved
equalities rather than abbreviations of the conclusions.

## Fixed construction and indexing

For \(n\ge0\), set

\[
q_n=b^{3^{n+1}}+1,\qquad
r_n=a_n(a_n-1)+1,\qquad a_n=b^{3^{n+1}},\qquad
p_0=b^2-b+2.
\]

The factorization of \(a_n^3+1\) gives \(q_{n+1}=r_nq_n\). Define

\[
\eta(s)=\frac{2(1-s)}{1+2s},\qquad
w_n(s)=\min\!\left\{\left\lfloor\frac{r_n}{2}\right\rfloor,
\max\!\left\{(n+3)^2,\left\lceil q_n^{\eta(s)}\right\rceil\right\}\right\},
\]

\[
m_n(s)=\left\lfloor\frac{r_n}{w_n(s)}\right\rfloor.
\]

An admissible digit sequence has \(1\le c_n\le m_n(s)\), and its value is

\[
X_b(c)=\frac{p_0}{q_0}+\sum_{n=0}^{\infty}\frac{c_n}{q_{n+1}}.
\]

`H b s` is the image of all such sequences. `T b` uses only the digits
1 and 2. `Hfull b` uses the independently specified upper digit bound
\(\lfloor r_n/(n+3)^2\rfloor\). The common anchor is

\[
\alpha_b=\sum_{k=0}^{\infty}\frac1{b^{3^k}+1}.
\]

The seed absorbs the first two anchor summands; all subsequent digits are
1. The source uses zero-based variable digits: `c n` contributes at
denominator `denom b (n+1)`. A prefix of length `n` contains exactly `n`
variable digits.

## Arithmetic: explicit witnesses for every member

The denominator and alphabet edges prove the all-index cutoff
\((n+3)^2\le\lfloor r_n/2\rfloor\), positivity of every weight, at least
two digits in every alphabet, and monotonicity of the alphabets in `s`.
They also identify the two endpoint alphabets exactly.

[VariableTailEdge](Frontdoor/VariableTailEdge.lean) proves convergence and
the positive tail estimate directly for the admissible series. With the
integer recursion

\[
P_0=p_0,\qquad P_{n+1}=r_nP_n+c_n,
\]

the exact prefix identity and tail estimate yield

\[
0<q_nX_b(c)-P_n\le\frac2{w_n(s)}\le\frac2{(n+3)^2}.
\]

[NativeArithmetic](Frontdoor/NativeArithmetic.lean) turns these explicit
integers into `QuadraticWitness`. The existing project theorem
`IrrationalityOperator.Intermediate.E01_integer_form_soundness` then gives
irrationality. Its input is a proved family of arbitrarily small positive
integer linear forms, not an assumption of irrationality. The initial
residual also gives the strict interval localization.

[AnchorBridge](Frontdoor/AnchorBridge.lean) reuses the established
`IrrationalityOperator.Intermediate.B10_cubic_summable` theorem to identify
the all-ones sequence with the independently defined anchor. Thus every
family is nonempty for the same explicit reason.

## Topology: actual compact coding and no isolated points

[NativeTopology](Frontdoor/NativeTopology.lean) proves continuity of the
actual series map using a uniform summable bound. The admissible digit
space is compact as a product of finite discrete sets; its image is
therefore compact.

Every alphabet contains at least two digits. Changing one sufficiently
late digit by one keeps the sequence admissible and changes its value by
an absolute amount exactly \(1/q_{n+1}>0\). These distances tend to zero. This supplies nearby
distinct points and proves perfectness of the image. Together with the
common anchor, perfectness gives cardinality continuum via the standard
perfect-set cardinality theorem for the reals.

## Critical scaling and the finite upper bound

Let

\[
N_n=\prod_{j<n}m_j(s),\qquad D_n=\frac2{w_n(s)q_n}.
\]

For every fixed \(0<s<1\), the interior clipping proof eventually identifies
\(w_n(s)=\lceil q_n^{\eta(s)}\rceil\). The cubic denominator error and the
ceiling/floor logarithmic errors are summable. The count transfer and
identity

\[
1-\eta(s)/2=s(1+\eta(s))
\]

give the stronger quantitative result

\[
N_nD_n^s\longrightarrow
L_{b,s}=\exp\bigl(\operatorname{countLogConstant}(b,s)+s\log2\bigr)>0.
\]

This is the theorem
[`concrete_scale_product_limit`](Frontdoor/ConcreteScaleLimit.lean).
It supplies both eventual positive lower and finite upper scale bounds.

[FiniteCoverEdge](Frontdoor/FiniteCoverEdge.lean) constructs the actual
finite prefix covers, with \(N_n\) prefix intervals of diameter at most \(D_n\).
[NativeHausdorffUpper](Frontdoor/NativeHausdorffUpper.lean) combines these
covers, \(D_n\to0\), and the scale limit to prove
\(\mathcal H^s(H_{b,s})\le L_{b,s}<\infty\). The limit is a cylinder-cover
quantity; no equality with Hausdorff measure is asserted.

## Critical positivity: probability, grid count, and mass distribution

[CodingMeasureEdge](Frontdoor/CodingMeasureEdge.lean) forms the independent
product of the uniform finite digit laws and pushes it through the actual
series map. The resulting probability measure \(\nu\) satisfies
\(\nu(H_{b,s})=1\). Every code-space prefix cylinder of length `n` has
mass \(1/N_n\) under the original product law.

[PrefixSeparationEdge](Frontdoor/PrefixSeparationEdge.lean) proves that
distinct finite digit prefixes have distinct integer numerators.
[PrefixGridEdge](Frontdoor/PrefixGridEdge.lean) counts the numerators whose
prefix intervals can intersect a prescribed real interval.
[NativeCodingMeasure](Frontdoor/NativeCodingMeasure.lean) combines these
two ingredients into the explicit grid estimate

\[
\nu([a,z])\le
\frac{(z-a)q_n+2}{N_n}\qquad(a\le z).
\]

The lower route does not assume injectivity of the entire infinite coding
map. Finite prefix separation and the cylinder mass bound suffice.

[FrostmanScaleEdge](Frontdoor/FrostmanScaleEdge.lean) uses adjacent scales
and an eventual bound \(c\le N_nD_n^s\), with \(c>0\), to obtain the small
interval estimate \(\nu(I)\le(12/c)|I|^s\). The prefix growth
\(N_n\ge2^n\) makes every singleton have zero mass. Consequently
[FrostmanMeasureEdge](Frontdoor/FrostmanMeasureEdge.lean) also handles
arbitrary sets of diameter zero, and establishes for every sufficiently
small set \(A\)

\[
\nu(A)\le\frac{24}{c}\bigl(\operatorname{diam}A\bigr)^s.
\]

Rescaling the measure by \(c/24\) fits Mathlib's
`Measure.le_hausdorffMeasure` comparison theorem. Since \(\nu(H_{b,s})=1\),
this gives strict positivity of the critical Hausdorff measure.
[NativeHausdorffLower](Frontdoor/NativeHausdorffLower.lean) supplies every
measure and grid premise with the concrete native proofs and combines
positivity with the finite upper bound.

## Assembly, endpoint dimensions, and strict nesting

[DimensionClosure](Frontdoor/DimensionClosure.lean) first derives the
interior dimensions from positive finite critical measure. Monotonicity
and comparison with all interior parameters force the endpoint dimensions
0 and 1. No positive finite endpoint-measure premise is introduced.

Alphabet monotonicity gives inclusion. Unequal dimensions then rule out
equality and yield strict inclusion for every \(0\le s<t\le1\).
[Assembly](Frontdoor/Assembly.lean) packages the arithmetic, topology,
cardinality, and dimension consequences. [ProjectAssembly](Frontdoor/ProjectAssembly.lean)
supplies all three concrete certificates and proves `frontdoor_native`.

The two historical declarations in `ProjectInputs.lean` remain available
for compatibility. Their presence in an imported module does not establish
that the endpoint depends on them. The native [WorkCheck](Frontdoor/WorkCheck.lean)
prints the transitive axiom dependencies of the endpoint, its legacy alias,
and the key arithmetic, topology, measure, and scale-limit results. The
matching output is the evidence for any claim of independence from those
research inputs.

## Scope and reproducibility

The proved target is this explicit nested continuum of irrational compact
perfect sets with prescribed dimensions. The target does not assert
transcendence, a non-Liouville property, numerical irrationality exponents,
density over all reals, or a classification of constructible numbers.
Those questions require their own theorem statements and proofs.

[FRONTDOOR_SPINE.json](FRONTDOOR_SPINE.json) lists the module graph and
matching evidence. [FRONTDOOR_ADMISSION.json](FRONTDOOR_ADMISSION.json)
retains successful and failed immutable requests, exact source and worker
bindings, and the final axiom inspection. An intermediate gate is scoped
to the source commit actually built; the final integrated work check binds
the complete endpoint to its own exact source.

Native work-check closure, provider final certification, database admission,
and binary publication are distinct. No assistant-local Lean or Lake
execution, local kernel audit, explicit hashing, or provider-pin change is
part of this work.
