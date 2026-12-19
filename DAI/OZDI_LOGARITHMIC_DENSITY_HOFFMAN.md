# Numerical odd-zeta logarithmic density from the Hoffman theorem

19 December 2026 · Direct mathematical deduction and KING specialization

**CORRECTION:** The numerical conclusion has an unconditional proof using
the published odd-zeta algebraic independence theorem. The earlier open
arithmetic task concerned a derivation internal to the KING program.
The argument below uses the external theorem explicitly.

## The frozen conclusion

Write $T=\{j\ge1:\zeta(2j+3)\text{ is transcendental over }\mathbb Q\}$.
Take $\rho=1$. Then

$$
\boxed{\displaystyle
\liminf_{N\to\infty}
\frac{1}{\log N}\sum_{\substack{1\le j\le N\\ j\in T}}\frac1j
\ \ge\ \frac{1}{2}.}
$$

The [December 11 edition](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026)
proves algebraic independence of $\pi,\zeta(3),\zeta(5),\ldots$ over
$\overline{\mathbb Q}$. The [Lean declaration](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L13-L17)
uses an optional natural-number index. Its empty index gives $\pi$.
The index `some j` gives $\zeta(2j+3)$. We use $j\ge1$, so $\zeta(5)$ is first.

A polynomial relation over $\mathbb Q$ for any one coordinate would be a
relation over $\overline{\mathbb Q}$ in that coordinate alone. Thus every
index in the sum qualifies. The numerator is the harmonic number
$\mathcal H_N=\sum_{j=1}^N1/j$. For $N\ge2$,

$$
\log(N+1)\le \mathcal H_N\le 1+\log N.
$$

Dividing by $\log N$ proves the stated bound. This argument has no
projection, height, density or conjectural hypothesis.

## What this gives for the KING construction

This is a second, arithmetic verification on paper. It uses the same
external theorem. It does not derive independence from KING.

Use the [projection notation](OZDI_KING_PROJECTION_BOUND.md) and put
$x_j=\zeta(2j+3)-1$ for $1\le j\le N$. Translation by one is an
invertible polynomial substitution over $\mathbb Q$. Hence these $N$
coordinates are algebraically independent, the dimension and
transcendence degree are $d=u=N$, and $W=\overline{\mathbb Q}^{\,N}$.
Its sole Plücker coordinate can be normalized to one, so $D_N=1$ and
$H_N=0$. The algebraic fraction is zero.

Let $Q_N=\lceil e^{\sqrt N}\rceil$, $T_V=Vx$ and
$X=(Z+Q_N Z')x-Q_N X'$, with the free entries as in the projection note.
Use the relation

$$
G_N=\det\begin{pmatrix}
V&T_V\\
Z+Q_NZ'&X+Q_NX'
\end{pmatrix}.
$$

With all entries still formal, this is a nonzero integer polynomial.
At the prescribed values its last column is the combination of the
first $N$ columns with coefficients $x_j$. Its determinant therefore
vanishes. Expanding in the last row gives two groups of $(N+1)!$
monomials. Each permutation selects distinct row-labelled variables and
the two groups use disjoint sets of last-row variables. Thus

$$
B_N=\|\operatorname{coeff}G_N\|_2^2=(N+1)!(1+Q_N^2),
\qquad J_N=\tfrac12\log B_N.
$$

Immediately $D_N(H_N+\sqrt N)=\sqrt N\le\log Q_N\le J_N$.

### Exact eventual cutoff for this determinant

The half-saving condition is $B_N\le N^N$. It holds for every $N\ge12$
and fails at $N=11$. This cutoff concerns this particular determinant
and scaling only.

The exponential series gives $8/3<e<11/4$. For the upper bound sum
through $1/3!$ and bound the tail starting at $1/4!$ by a geometric
series with ratio $1/5$. Since $\sqrt{12}<7/2$ and
$(11/4)^7<36^2$, we have $Q_{12}\le36$. Therefore

$$
 B_{12}\le 13!(1+36^2)=8\,076\,445\,977\,600
 < 8\,916\,100\,448\,256=12^{12}.
$$

For $N\ge12$, $\sqrt{N+1}-\sqrt N<1/6$ and $Q_N\ge10$.
The power series gives $e^{1/6}\le 6/5$, so
$Q_{N+1}\le(6/5)Q_N+1\le (13/10)Q_N$. Set $R_N=B_N/N^N$.
Using $(1+1/N)^N\ge2$ gives

$$
\frac{R_{N+1}}{R_N}
 =\frac{N+2}{N+1}
 \left(\frac{N}{N+1}\right)^N
 \frac{1+Q_{N+1}^2}{1+Q_N^2}
 \le\frac{14}{13}\frac12\left(\frac{13}{10}\right)^2
 =\frac{91}{100}.
$$

Conversely $\sqrt{11}>13/4$ gives
$e^{\sqrt{11}}>(8/3)^3(1+1/4+1/32)>24$. Hence
$B_{11}\ge12!(1+25^2)=299\,855\,001\,600>285\,311\,670\,611=11^{11}$.
This proves the cutoff. The passing scales contain the whole tail from
12, so their lower logarithmic density is one. The projective prefix
estimate holds eventually since its left side is zero and its right
side is nonnegative. These facts give the requested $\rho=1$ inputs
to the earlier logarithmic transfer.

## Lean evidence and build boundary

- The [shared proof](https://github.com/randogelist/attack-on-stokes/blob/42f2b84d7bbd4f18f1fdb3435f4930b43b8b649c/OZDI_asym/OZDI_asym/LogarithmicDensity/Hoffman.lean) takes the exact upstream theorem statement as a parameter. [Its application](https://github.com/randogelist/attack-on-stokes/blob/42f2b84d7bbd4f18f1fdb3435f4930b43b8b649c/OZDI_asym/OZDI_asym/LogarithmicDensity.lean) uses the established numerical sites. The [E-01 request](https://github.com/randogelist/test/blob/2613a450d31e9281526a4a56c19993a914d25774/requests/ozdi-logarithmic-density-42f2b84d7b-e01.json) [finished with build exit 0](https://github.com/randogelist/test/actions/runs/50449091750/job/155662967718) on Lean 4.33.0. All eleven printed dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`.
- The [standalone file](https://github.com/randogelist/attack-on-stokes/blob/42f2b84d7bbd4f18f1fdb3435f4930b43b8b649c/OZDI_asym/Upstream434/LogarithmicDensity.lean) includes the same deduction and applies `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta` from the proof module. Its final theorem has no hypotheses. The file is for the [upstream Lean 4.34.1 checkout](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/lean-toolchain). This file was inspected statically. The 4.33.0 receipt excludes it.
- The private controller [restricts package names](https://github.com/randogelist/test/blob/2613a450d31e9281526a4a56c19993a914d25774/ci/build_package.py#L29) and [validates every entry](https://github.com/randogelist/test/blob/2613a450d31e9281526a4a56c19993a914d25774/ci/build_package.py#L111). Nine names in the [upstream manifest](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/lake-manifest.json) contain guillemets, including `«doc-gen4»`. The current controller cannot accept that manifest unchanged. The two toolchain pins and the CI contract are unchanged.
- The determinant cutoff is a paper calculation. No end-to-end native verification of the upstream application, independent final certification or result about positive-order zeta derivatives is claimed.
