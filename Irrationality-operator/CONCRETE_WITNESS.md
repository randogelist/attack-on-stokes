# Concrete cubic lacunary irrational witness

**Native work-check complete.** The two concrete edges E09/E10 and both bridges B08/B09 have matching successful native builds. At completion of the single-constant extension, the local graph contained 10 edges and 9 bridges, with 0 open bridges. The subsequent infinite-family extension is recorded in [WITNESSED_FAMILY.md](WITNESSED_FAMILY.md). This document specifies the concrete witness and the Lean endpoints. Exact source/request/result bindings are in [ADMISSION_EVIDENCE.json](ADMISSION_EVIDENCE.json); the numerical certificate is in [CONCRETE_WITNESS_VALUES.json](CONCRETE_WITNESS_VALUES.json).

The source uses Lean 4.33.0 and Mathlib at commit `db584cd6d46c92f209a44c0f1c829460d327499d`. All declarations below belong to `IrrationalityOperator.Intermediate`.

## 1. The explicit value

Choose the family parameters

$$
b=2,\qquad d=3,\qquad c=e=1,\qquad w_j=1\quad(j\ge0).
$$

The resulting real number is

$$
\boxed{\displaystyle
\alpha=\sum_{j=0}^{\infty}\frac{1}{2^{3^j}+1}
=\frac13+\frac19+\frac1{513}+\frac1{134217729}+\cdots.}
$$

In [ConcreteCore.lean](Intermediate/ConcreteCore.lean), this is `ternaryValue`. The identity with the displayed series is the statement `B08_ternary_value_eq` in [Bridge08.lean](Intermediate/Bridge08.lean).

The specialization supplies all hypotheses of the existing [B07 family theorem](Intermediate/Bridge07.lean). The arithmetic conditions are immediate, unit weights have cofinal positive support, and their growth condition is

$$
\frac{\log(1+w_j)}{3^j}
=\log 2\left(\frac13\right)^j\longrightarrow0.
$$

E09 supplies these side conditions. B08 then specializes B07 to give both summability and irrationality of this exact real number. No parameter, weight sequence, or eventual cutoff remains to be chosen.

## 2. Exact integer numerators and nested denominators

For every natural number $n$, define

$$
a_n=2^{3^n},\qquad q_n=a_n+1,\qquad f_n=a_n^2-a_n+1,
$$

and the integer numerator recurrence

$$
p_0=1,\qquad p_{n+1}=f_np_n+1.
$$

The cubic factorization gives

$$
q_{n+1}=a_n^3+1=(a_n+1)(a_n^2-a_n+1)=f_nq_n.
$$

Thus $q_n$ divides $q_{n+1}$. A single denominator $q_n$ clears the whole prefix through index $n$.

Write

$$
S_n=\sum_{j=0}^{n}\frac1{q_j}.
$$

Starting from $S_0=1/3=p_0/q_0$, the induction step is

$$
S_{n+1}=\frac{p_n}{q_n}+\frac1{q_{n+1}}
=\frac{f_np_n+1}{q_{n+1}}
=\frac{p_{n+1}}{q_{n+1}}.
$$

Consequently,

$$
\boxed{q_nS_n=p_n\in\mathbb Z.}
$$

The formal prefix function is indexed by the number of terms: `partialSum ... (n + 1)` equals $S_n$. This indexing is used in `E10_ternary_prefix_clearing`. The integers $p_n,q_n,f_n$ are respectively `ternaryNumerator n`, `ternaryDenominator n`, and `ternaryFactor n`.

The exact initial values are:

| $n$ | $p_n$ | $q_n$ |
|---:|---:|---:|
| 0 | 1 | 3 |
| 1 | 4 | 9 |
| 2 | 229 | 513 |
| 3 | 59913958 | 134217729 |
| 4 | 1079313907650850932799207 | 2417851639229258349412353 |

The construction and the argument below do not require these fractions to be in lowest terms.

## 3. A positive residual bound at every index

Let $t_j=1/(2^{3^j}+1)$. For $a=2^{3^j}\ge2$,

$$
2(a+1)\le a^3+1,
\qquad
t_{j+1}=\frac1{a^3+1}\le\frac12t_j.
$$

Every tail therefore has a geometric upper bound:

$$
\sum_{j=m}^{\infty}t_j
\le\sum_{k=0}^{\infty}2^{-k}t_m
=2t_m
\le\frac2{2^{3^m}}.
$$

This is the all-index statement `B09_ternary_tail_bound`. Summability comes from B08, so the tail identity is an identity of convergent sums. Every omitted term is positive.

Define the real residual of the integer linear form by

$$
L_n=q_n\alpha-p_n=q_n(\alpha-S_n).
$$

It is strictly positive. Apply the tail bound at $m=n+1$, and use $a_n\ge2$:

$$
\begin{aligned}
0<L_n
&\le(a_n+1)\frac2{a_n^3}\\
&\le\frac3{a_n^2}
=\frac3{4^{3^n}}.
\end{aligned}
$$

The second inequality follows from $2(a_n+1)\le3a_n$. Hence the concrete witness is

$$
\boxed{\displaystyle
\forall n\in\mathbb N,\qquad
0<q_n\alpha-p_n\le\frac3{4^{3^n}}.}
$$

Equivalently, the rational approximation itself satisfies

$$
0<\alpha-\frac{p_n}{q_n}
\le\frac3{q_n4^{3^n}}
=\frac3{q_n(q_n-1)^2}.
$$

In Lean, `B09_ternary_integer_witness` writes the upper bound as `3 / ((2 : ℝ)^(3^n))^2`, which is exactly $3/4^{3^n}$. The residual $L_n$ is real; its coefficients $q_n,p_n$ are integers.

## 4. Why this excludes every rational number

Suppose $\alpha=A/B$, with integers $A$ and $B>0$. For every $n$,

$$
BL_n=q_nA-Bp_n
$$

is an integer. It is positive because $L_n>0$, and hence is at least one. On the other hand,

$$
0<q_nA-Bp_n\le\frac{3B}{4^{3^n}}.
$$

Choose $n$ such that $4^{3^n}>3B$. Such an $n$ exists for every fixed positive denominator $B$. The displayed positive integer would then be strictly less than one, a contradiction.

This proves irrationality for all rational denominators. The decisive ingredient is the family of positive residuals with upper bounds tending to zero, not a single numerical approximation.

The current Lean organization obtains `Irrational ternaryValue` through the B07-to-B08 specialization. B09 supplies the explicit residual family and combines it with that irrationality statement. The argument in this section explains mathematically why the residual family also suffices on its own; it is not presented as an additional separately exported Lean theorem.

## 5. What the finite $n=3$ instance establishes

At $n=3$, the exact instance is

$$
0<134217729\alpha-59913958
\le\frac3{18014398509481984}.
$$

It rules out every representation $\alpha=A/B$ with

$$
1\le B\le6004799503160661,
$$

because

$$
3\cdot6004799503160661
=18014398509481983
<18014398509481984.
$$

Multiplication by such a $B$ again produces a positive integer strictly below one. This conclusion requires no assumption that $A/B$ is reduced.

For a general fixed $n$, the same calculation excludes positive denominators through

$$
D_n=\frac{4^{3^n}-1}{3}.
$$

This is an integer because $4^{3^n}\equiv1\pmod3$. The exact values in the numerical certificate are:

| $n$ | Residual upper bound | Positive denominators excluded through $D_n$ |
|---:|---:|---:|
| 0 | $3/4$ | 1 |
| 1 | $3/64$ | 21 |
| 2 | $3/262144$ | 87381 |
| 3 | $3/18014398509481984$ | 6004799503160661 |
| 4 | $3/4^{81}$ | 1948668849774537224271579776955044026207910057301 |

The $n=3$ instance is a finite denominator exclusion. By itself it leaves larger denominators open. Full irrationality uses the statement for every $n$, so that $D_n$ grows beyond any proposed denominator. The displayed finite exclusions are arithmetic consequences of the witness theorem, not additional named Lean endpoints in this extension.

## 6. Exact decimal enclosure

The numerical certificate uses the prefix through $n=4$, with the exact numerator and denominator listed above. Its remaining tail satisfies

$$
0<\alpha-\frac{p_4}{q_4}
\le\frac2{2^{3^5}}
=\frac1{2^{242}}.
$$

Define the terminating decimals

```text
L = 0.446393769633816408859071483106018317804597168347244806765811
U = 0.446393769633816408859071483106018317804597168347244806765812
```

Exact rational comparisons give

$$
L<\frac{p_4}{q_4}<\alpha
\le\frac{p_4}{q_4}+\frac1{2^{242}}<U.
$$

Thus $L<\alpha<U$. These comparisons use integer and rational arithmetic, not rounded floating-point values. The large integers and the tail denominator are recorded in [CONCRETE_WITNESS_VALUES.json](CONCRETE_WITNESS_VALUES.json). This decimal enclosure is an exact arithmetic certificate accompanying the source; it is not a separate formal Lean endpoint or native build result.

## 7. Module specification and dependency order

The two new edges share definitions and can be built independently. B08 joins the constant-weight side conditions to the existing family theorem. B09 joins the exact prefix arithmetic to the specialized convergent irrational series.

```mermaid
flowchart TD
  C["ConcreteCore"] --> E09["E09: unit weights"]
  C --> E10["E10: nested denominators"]
  E09 --> B08["B08: concrete irrationality"]
  B07["B07: family theorem"] --> B08
  B08 --> B09["B09: explicit residuals"]
  E10 --> B09
```

| Module | Contract | Principal declarations |
|---|---|---|
| [ConcreteCore](Intermediate/ConcreteCore.lean) | Define the real value and integer recurrences; import no edge or bridge. | `ternaryValue`, `ternaryDenominator`, `ternaryFactor`, `ternaryNumerator` |
| [Edge09](Intermediate/Edge09.lean) | Supply constant-weight growth, cofinal support, and positive sequence denominators. | `E09_constant_one_growth`, `E09_constant_one_cofinal`, `E09_ternary_denominator_pos` |
| [Edge10](Intermediate/Edge10.lean) | Prove denominator nesting, positivity, and exact clearing of each complete prefix. | `E10_ternary_denominator_step`, `E10_ternary_denominator_pos`, `E10_ternary_prefix_clearing` |
| [Bridge08](Intermediate/Bridge08.lean) | Identify the displayed series, establish summability, and specialize irrationality. | `B08_ternary_term_eq`, `B08_ternary_value_eq`, `B08_ternary_summable`, `B08_ternary_irrational`, `B08_ternary_displayed_irrational` |
| [Bridge09](Intermediate/Bridge09.lean) | Establish every tail bound, every positive residual bound, and the combined concrete witness. | `B09_ternary_tail_bound`, `B09_ternary_integer_witness`, `B09_ternary_concrete_irrational_witness` |

The final combined statement is:

```lean
theorem B09_ternary_concrete_irrational_witness :
    Irrational ternaryValue ∧
      ∀ n : ℕ,
        0 < (ternaryDenominator n : ℝ) * ternaryValue -
          (ternaryNumerator n : ℝ) ∧
        (ternaryDenominator n : ℝ) * ternaryValue -
          (ternaryNumerator n : ℝ) ≤
            3 / ((2 : ℝ)^(3^n))^2
```

Build and submission order is edges first: E09 and E10 may run concurrently on the assigned workers. The bridge phase follows: B08 requires E09 and the existing B07; B09 requires E10 and B08. Each bridge's inputs must exist before its submission, and bridge completion must be reported only after matching successful native evidence is available.

## 8. Optional constructed operator interpretation

There is a direct mathematical interpretation on the Hilbert space $\ell^2(\mathbb N)$: define the diagonal operator $D$ on its standard basis by

$$
D e_j=2^{-3^j}e_j.
$$

Its diagonal entries are positive and summable, so $D$ is a positive trace-class operator. The operator $D(I+D)^{-1}$ has diagonal entries $1/(2^{3^j}+1)$, giving the explicit resolvent-trace value

$$
\operatorname{tr}\bigl(D(I+D)^{-1}\bigr)=\alpha.
$$

The finite diagonal truncation of $D(I+D)^{-1}$ through $n$ has trace $S_n=p_n/q_n$, connecting the same exact approximants to finite traces. This is a constructed operator interpretation of the series. The current Lean modules formalize the real series and its integer witnesses; they do not define $D$ or formalize this operator trace statement.

## 9. Evidence record for this extension

| Module | Native build evidence | Evidence binding |
|---|---|---|
| E09 | [Native work pass](https://github.com/randogelist/test/actions/runs/47661882378/job/146121087653) | Source `266ccea12ebe0bd67834c7c34b8bdba690ff2d8c`; worker `leaner-e-05`. |
| E10 | [Native work pass](https://github.com/randogelist/test/actions/runs/47661634601/job/146120310936) | Source `ade833873a8227a2acebab340048cd5891ded853`; worker `leaner-e-09`. |
| B08 | [Native work pass](https://github.com/randogelist/test/actions/runs/47662343281/job/146122541982) | Source `be0fc3d4c0a4992284678a83eb93f124cfe74c8f`; worker `leaner-e-05`. |
| B09 | [Native work pass](https://github.com/randogelist/test/actions/runs/47662586218/job/146123312634) | Source `be0fc3d4c0a4992284678a83eb93f124cfe74c8f`; worker `leaner-e-09`. |

Each pass has a matching native `finished` receipt with phase `build`, exit code 0, and a `Built Intermediate...` line for the submitted target. B08 and B09 use source `be0fc3d4c0a4992284678a83eb93f124cfe74c8f`. Both bridge completion signals were issued after those observations. The first E09 and B08 attempts required scoped proof corrections; their failed requests and diagnostics remain in the evidence record.

These are native intermediate work checks. Final certification, a separate axiom audit, database admission, and theorem-binary publication remain separate gates. The decimal enclosure and finite denominator exclusions use exact rational arithmetic and are mathematical consequences of the formal all-index bound.
