# An infinite family of witnessed irrational numbers

Project context: Number-Theory / Irrationality-operator. This report records a quantified specialization of the existing lacunary-family result.

**Native work-check complete.** All six new targets E11, E12, B10, B11, B12 and B13 have matching successful native builds. B13 proves an infinite strictly decreasing family whose every member is irrational and has the explicit integer witness bounds below. The expanded local graph has 12 edges, 13 bridges, and 0 open bridges. The numerical examples were independently checked with exact integer and rational arithmetic.

## 1. The family and its quantified statement

For every natural number \(b\ge 2\), define

\[
\alpha_b=\sum_{j=0}^{\infty}\frac{1}{b^{3^j}+1}
=\frac1{b+1}+\frac1{b^3+1}+\frac1{b^9+1}+\frac1{b^{27}+1}+\cdots.
\]

The family statements cover every base \(b\ge2\), with no finite upper limit on the base:

1. The series converges and \(\alpha_b\) is irrational.
2. Explicit integers \(p_{b,n}\) and positive integers \(q_{b,n}\) satisfy, for every \(n\ge0\),

   \[
   0<q_{b,n}\alpha_b-p_{b,n}\le\frac3{b^{2\cdot3^n}}.
   \]

3. If \(2\le b<c\), then \(\alpha_c<\alpha_b\).

Consequently, \(\beta_k:=\alpha_{k+2}\), for \(k\in\mathbb N\), is a strictly decreasing sequence of distinct irrational numbers. Its range is infinite, and every member has the explicit witness sequence in item 2.

The quantified coverage is convergence, irrationality, integer witnesses, strict decrease, injectivity, and infinitude. Rational or algebraic independence of different members is outside this conclusion.

## 2. The integer witness recurrence

Set

\[
a_{b,n}=b^{3^n},\qquad
q_{b,n}=a_{b,n}+1,\qquad
f_{b,n}=a_{b,n}^2-a_{b,n}+1.
\]

The numerators are generated entirely by integer arithmetic:

\[
p_{b,0}=1,\qquad
p_{b,n+1}=f_{b,n}p_{b,n}+1.
\]

The identity

\[
a^3+1=(a^2-a+1)(a+1)
\]

gives

\[
q_{b,n+1}=f_{b,n}q_{b,n}.
\]

Thus a single denominator clears the whole prefix through index \(n\):

\[
\frac{p_{b,n}}{q_{b,n}}
=\sum_{j=0}^{n}\frac1{b^{3^j}+1}.
\]

The Lean prefix function counts the number of included terms, so this identity is exported with `partialSum ... (n + 1)`. The recurrence specifies a useful integer pair; it does not require the fraction to be reduced to lowest terms.

## 3. Why the residual has the stated bound

Write \(t_{b,j}=1/(b^{3^j}+1)\). For \(a=b^{3^j}\ge2\),

\[
a^3+1\ge2(a+1),
\qquad
t_{b,j+1}\le\tfrac12t_{b,j}.
\]

Summing the geometric comparison gives, at every starting index \(m\),

\[
0<\sum_{j=m}^{\infty}t_{b,j}
\le2t_{b,m}
\le\frac2{b^{3^m}}.
\]

Use \(m=n+1\) and the exact prefix identity. With \(a=a_{b,n}\),

\[
\begin{aligned}
0<q_{b,n}\alpha_b-p_{b,n}
&=q_{b,n}\sum_{j=n+1}^{\infty}t_{b,j}\\
&\le(a+1)\frac2{a^3}\\
&\le\frac3{a^2}
=\frac3{b^{2\cdot3^n}}.
\end{aligned}
\]

The last step uses \(2(a+1)\le3a\), valid for \(a\ge2\). Positivity is strict because every omitted term is positive.

The residual is a real linear form with integer coefficients. Its arithmetic usefulness is visible under a hypothetical rational representation \(\alpha_b=A/D\), where \(A\in\mathbb Z\) and \(D\) is a positive integer:

\[
D(q_{b,n}\alpha_b-p_{b,n})=q_{b,n}A-Dp_{b,n}
\]

would be a positive integer. The upper bound tends to zero as \(n\to\infty\), so some \(n\) makes this positive integer strictly smaller than one. This explains how the witness sequence certifies irrationality. In the module construction, the irrationality endpoint is also supplied directly by the existing general family theorem through Bridge10.

### A finite denominator exclusion at each index

At a fixed \(n\), the bound excludes every rational representation with positive denominator at most

\[
D_{b,n}=\left\lfloor\frac{b^{2\cdot3^n}-1}{3}\right\rfloor.
\]

Indeed, \(3D_{b,n}<b^{2\cdot3^n}\), so the scaled positive integer above would be less than one for every \(1\le D\le D_{b,n}\). The subtraction by one preserves strictness when the base is divisible by three.

## 4. Distinctness and infinitude

For \(2\le b<c\), every exponent \(3^j\) is positive. Hence

\[
b^{3^j}<c^{3^j},\qquad
\frac1{c^{3^j}+1}<\frac1{b^{3^j}+1}.
\]

Both series converge. Their termwise comparison, with a strict inequality already at \(j=0\), implies

\[
\alpha_c<\alpha_b.
\]

The reindexing \(\beta_k=\alpha_{k+2}\) covers every admissible base and preserves this strict order. Therefore distinct indices give distinct values. The formal range statement is

```lean
Set.Infinite (Set.range cubicFamilyItem)
```

and the accompanying quantified statement asserts irrationality of every value in this range. Bridge13 assembles the range and distinctness results with the witness family.

## 5. Exact examples

The following values come from [WITNESSED_FAMILY_VALUES.json](WITNESSED_FAMILY_VALUES.json). Each witness pair in this table uses \(n=2\), so its prefix contains the terms with exponents \(1,3,9\).

| Base \(b\) | Leading decimal digits of \(\alpha_b\) | \(p_{b,2}\) | \(q_{b,2}\) | Excluded denominators through \(D_{b,2}\) |
|---:|---|---:|---:|---:|
| 2 | 0.446393769633816408… | 229 | 513 | 87,381 |
| 3 | 0.285765088396798481… | 5,625 | 19,684 | 129,140,162 |
| 4 | 0.215388430067329205… | 56,463 | 262,145 | 22,906,492,245 |
| 5 | 0.174603686602912459… | 341,023 | 1,953,126 | 1,271,565,755,208 |
| 6 | 0.147465537017038714… | 1,486,113 | 10,077,697 | 33,853,318,889,471 |

For example, the base-three pair gives

\[
0<19684\alpha_3-5625\le\frac1{129140163},
\]

which excludes every positive rational denominator at most \(129140162\).

### Rigorous decimal enclosures

For each row below, \(L_b<\alpha_b<U_b\), and the interval width is exactly \(10^{-40}\).

| \(b\) | Lower endpoint \(L_b\) | Upper endpoint \(U_b\) |
|---:|---|---|
| 2 | 0.4463937696338164088590714831060183178045 | 0.4463937696338164088590714831060183178046 |
| 3 | 0.2857650883967984813010047804504084780423 | 0.2857650883967984813010047804504084780424 |
| 4 | 0.2153884300673292054091084686646026308760 | 0.2153884300673292054091084686646026308761 |
| 5 | 0.1746036866029124594430385618837330515106 | 0.1746036866029124594430385618837330515107 |
| 6 | 0.1474655370170387143024687487029127067551 | 0.1474655370170387143024687487029127067552 |

These intervals use the exact prefix through \(n=4\), whose exponents are \(1,3,9,27,81\), and the omitted-tail estimate

\[
0<\alpha_b-\sum_{j=0}^{4}\frac1{b^{3^j}+1}\le\frac2{b^{243}}.
\]

Independent exact-rational checks established that each lower endpoint lies below that prefix and that the prefix plus the tail bound lies below the corresponding upper endpoint. All 25 stored prefix rows, their recurrence values, residual bounds, and denominator-exclusion endpoints were also checked exactly. These calculations are separate from formal Lean numeric endpoints.

## 6. Size and asymptotic behavior

Taking \(m=1\) in the tail bound yields the explicit estimate

\[
0<\alpha_b-\frac1{b+1}\le\frac2{b^3}
\qquad(b\ge2).
\]

Therefore, as integer bases tend to infinity,

\[
\alpha_b=\frac1{b+1}+O(b^{-3}).
\]

Multiplying the explicit estimate by \(b\) gives

\[
\frac{b}{b+1}<b\alpha_b
\le\frac{b}{b+1}+\frac2{b^2}.
\]

Both bounding expressions tend to one, so \(b\alpha_b\to1\). In particular, the strictly decreasing family tends to zero. These asymptotic statements are mathematical corollaries of the exported tail bound; this batch does not add separate Lean endpoints for the `BigO` or limit formulations.

## 7. Source spine and evidence boundary

`Intermediate/CubicFamilyCore.lean` defines the common value, denominator, factor, numerator recurrence, and indexed family. It imports no edge or bridge.

| Module | Inputs | Endpoint contribution | New native evidence |
|---|---|---|---|
| E11: `Intermediate/Edge11.lean` | Shared definitions and Mathlib | Denominator factorization, positivity, casts, base lower bound, exact prefix clearing | [Native work pass](https://github.com/randogelist/test/actions/runs/47663843162/job/146127309490) |
| E12: `Intermediate/Edge12.lean` | Shared definitions and Mathlib | Strict comparison of powers and series terms as the base increases | [Native work pass](https://github.com/randogelist/test/actions/runs/47663843162/job/146127309502) |
| B10: `Intermediate/Bridge10.lean` | Existing E09 and B07, shared definitions | Summability and irrationality for every \(b\ge2\) | [Native work pass](https://github.com/randogelist/test/actions/runs/47664082604/job/146128064027) |
| B11: `Intermediate/Bridge11.lean` | E11 and B10 | Uniform tail bound and explicit integer witness for every \(b,n\) | [Native work pass](https://github.com/randogelist/test/actions/runs/47664355781/job/146128893153) |
| B12: `Intermediate/Bridge12.lean` | E12 and B10 | Strict decrease, injectivity, infinite range, and irrationality of every range member | [Native work pass](https://github.com/randogelist/test/actions/runs/47664355781/job/146128893187) |
| B13: `Intermediate/Bridge13.lean` | B11 and B12 | Final assembly of the infinite witnessed family | [Native work pass](https://github.com/randogelist/test/actions/runs/47664610390/job/146129688797) |

The final assembly endpoint is:

```lean
theorem B13_infinite_witnessed_irrational_family :
    StrictAnti cubicFamilyItem ∧
      Set.Infinite (Set.range cubicFamilyItem) ∧
      ∀ k : ℕ,
        Irrational (cubicFamilyItem k) ∧
          ∀ n : ℕ,
            0 < (cubicDenominator (k + 2) n : ℝ) * cubicFamilyItem k -
              (cubicNumerator (k + 2) n : ℝ) ∧
            (cubicDenominator (k + 2) n : ℝ) * cubicFamilyItem k -
              (cubicNumerator (k + 2) n : ℝ) ≤
                3 / (((k + 2 : ℕ) : ℝ)^(3^n))^2
```

`B13_original_member` identifies `cubicFamilyItem 0` with `ternaryValue`, the earlier concrete constant. The following component endpoints remain reusable:

```lean
B10_cubic_irrational (b : ℕ) (hb : 2 ≤ b)
B11_cubic_tail_bound (b m : ℕ) (hb : 2 ≤ b)
B11_cubic_integer_witness (b n : ℕ) (hb : 2 ≤ b)
B11_cubic_irrational_witness (b : ℕ) (hb : 2 ≤ b)
B12_cubic_family_strictAnti
B12_cubic_family_injective
B12_cubic_family_infinite
B12_cubic_infinite_irrational_family
```

All six targets passed their first native submissions. The four bridge signals were emitted after matching target-build observations. E11/E12 use source `c1e729cdfe8b92b2da0af4ffdcc2da5fe35f1a73`; B10-B13 use source `cb11e8d80a5bb54ac7be5700220247a011583c47`. Every successful record includes the immutable request, worker, source, target, run/attempt, a Built line, and a finished/build receipt with exit code 0. [ADMISSION_EVIDENCE.json](ADMISSION_EVIDENCE.json) contains the exact bindings and preserves earlier attempts from the preceding extensions.

These are native intermediate work checks. Final certification, a separate axiom audit, database admission, and theorem-binary publication remain separate gates.
