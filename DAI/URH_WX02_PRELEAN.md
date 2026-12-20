# WX-02 / WX-I02 · Literal Dedekind zeros in the selected Hecke family

**WX-02 remains open for the selected family.** The Euler construction has a [native Lean check](URH_WX_NATIVE.md).
The [grid criterion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindBoxes.lean)
in §7 is equivalent to the required zero cover. It uses only finitely
many strip values at each refinement. The independent
[Euler construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekind.lean)
in §6 gives a sufficient arithmetic input from real samples.
Section 8 splits the grid test into a cyclotomic sequence and the
remaining boxes. Worker 1 checked all four modules at `46b0812e33`.
Section 9 gives a single sequence covering all represented fields, with
finitely many exact circle integrals per stage. The [same run](URH_WX_NATIVE.md)
checked all six modules for §9.
Section 10 gives a finite test for standards known to come from
ordinary ideal-class characters. It uses a strict inequality at a
field-dependent cutoff. [Worker 2](URH_WX_NATIVE.md) checked all seven modules at `32785d4522`.
Section 11 lets the labels vary with the sample. For the shared WX-01
lifts it reduces the test for triviality to a root of the completion
polynomial at $1/2$, under a Grand exclusion at 1. The same run
checked its seven modules via `URHWXExtensionCheck`.

One attained equality at $s=2$ detects the trivial Euler factors of a
unitary Hecke candidate.
For zero coverage it suffices to find such candidates at unbounded stages
of a single Galois tower. With no character labels at all, §4 gives an
exact test using finitely many contour integrals at each stage. Section 5
shows why the selected objects must range over an infinite set.

The [task](URH_WX_TASKS/WX-02_Dedekind_to_Hecke.txt) and the
[revision 4 contract](https://github.com/randogelist/attack-on-stokes/blob/f57c96ae7f8fc21119781e9c776a0c511d9eca27/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4773-L4783)
use the same cover. The contract is pinned at `f57c96ae7`.

## 1. The witness and its normalization

Fix $F=$ [`selectedFamilies`](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L17),
$H=F.\mathrm{hecke}$ and $S=\{s\in\mathbb C\mid 0<\Re s<1\}$.
Write $h_L(s)=H.\mathrm{value}(L,s)$. The exact [`ZeroCover`](../The_end_of_rh/TheEndOfRH/Core/Family.lean#L14-L18)
required in slot `h2` is

$$
\forall d\in\mathrm{LiteralDedekindValue},\quad
\forall \rho\in S,\quad d.\mathrm{val}(\rho)=0
 \ \Longrightarrow\ \exists L\in H.\mathrm{Object},\quad h_L(\rho)=0.
\tag{1}
$$

[`literalCover_iff_trivialSector`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXTrivial.lean#L104-L108)
identifies the source marks with those of the trivial Hecke sector.
[`trivialSector_cover`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXTrivial.lean#L66-L86)
already lands there. The inclusion from that sector **into $H$** is the
remaining direction.

Take any [presentation of $d$](../The_end_of_rh/DedekindRH/LiteralCoverage.lean#L59-L75)
by a number field $K$ and a continuation $D$ with $D.\mathrm{value}=d.\mathrm{val}$.
Write $\zeta_K$ for this continued function away from 1. By the
[continuation contract](../The_end_of_rh/DedekindRH/Statement.lean#L15-L21),
on $\Re s>1$ it equals the ideal-counting series. The idèle class character
$\mathbf 1_K(x)=1$ is continuous, unitary, trivial on $K^\times$ and
unramified at every finite place. Its conductor is the unit ideal.
For the finite part, with $q_v=N\mathfrak p_v$,

$$
L_K(s,\mathbf 1_K)
=\prod_{v<\infty}(1-q_v^{-s})^{-1}
=\sum_{\mathfrak a\ne0}(N\mathfrak a)^{-s}
=\sum_{m\ge1}\#\{\mathfrak a\subseteq\mathcal O_K\mid N\mathfrak a=m\}\,m^{-s}.
\tag{2}
$$

All ideals here are integral. Unique factorization of ideals gives the
first expansion. Absolute convergence permits grouping by norm, exactly
as in [`NumberField.dedekindZeta`](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/NumberField/DedekindZeta.lean#L42-L49).
Even at rational primes ramified in $K$, each prime **of $K$** contributes
once. For the analytic continuation and the finite versus completed
normalization see [Paulin, §10.7](https://math.berkeley.edu/~apaulin/NumberTheoryNotes.pdf#page=95).

If the selected model represents this primitive finite part over $K$,
choose its label $L_K$. Its continued value is holomorphic on
$\Omega=\mathbb C\setminus\{1\}$, with the possible pole excluded, and
(2) gives the right-half-plane equality. These are precisely the two
fields of [`TrivialHeckeValues H`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXProduct.lean#L51-L69).
They make $h_{L_K}$ a second continuation over $K$.
[`DedekindContinuation.eq_of_strip`](../The_end_of_rh/DedekindRH/LiteralCoverage.lean#L36-L43)
then gives $h_{L_K}(\rho)=D.\mathrm{value}(\rho)=0$ **at the original point**.
The witness returned is $(L_K,\rho\in S,h_{L_K}(\rho)=0)$.
The argument uses the $D$ supplied by $d$. It works with any presentation,
without identifying the fields or demanding identical Hecke labels.

**Finite omissions and completions.** For a finite set $Q$ of prime
ideals put $P_Q(s)=\prod_{v\in Q}(1-q_v^{-s})$. Deleting those local
factors multiplies (2) by $P_Q$. Since $|q_v^{-s}|<1$ on $\Re s>0$,
$P_Q$ never vanishes there. In particular its value at 1 multiplies the
nonzero residue by $\prod_{v\in Q}(1-q_v^{-1})$. The strip zeros and their
orders are unchanged. For example, omitting 2 over $\mathbb Q$ gives
$(1-2^{-s})\zeta(s)$, whose value at 2 is $3\zeta(2)/4$.
This covers the rational field's marks but fails the full-value
equality over $\mathbb Q$.

More generally $h_L=uP_Q\zeta_K$ on $S$ suffices for the marks of $K$
whenever $u$ is holomorphic there. Standard discriminant powers, gamma factors of the
trivial character and pole-clearing factors $s(s-1)$ are holomorphic and
nonzero on $S$. They also preserve orders. Use the strip identity directly
in these cases. No value at a pole is used, and a shift of the argument
would require its own same-point proof.

## 2. A single real value can identify all the local factors

Here is a sufficient test for an actual selected candidate $L$ over $K$.
Use a connected open region $U\subseteq\Omega$ containing $S$ and
$\{\Re s>1\}$. Suppose $h_L$ and a known normalization $u$ are holomorphic
on $U$, $u$ is nonzero on the right, and the identified finite part has
the following expansion there with fixed data independent of $s$.

$$
f(s)=h_L(s)/u(s)=\prod_{v\notin Q}(1-a_vq_v^{-s})^{-1},
\qquad |a_v|\le1.
$$

This includes unitary characters with factor 1 at the omitted
places. It is enough that a separately continued Hecke model has this
expansion and that its normalized strip values agree with the selected
ones. In that case the following test uses the model's right values.

**Attainment test.** At any one real $\sigma>1$ define

$$
\Delta_\sigma=\log\frac{P_Q(\sigma)\zeta_K(\sigma)}{|f(\sigma)|}.
$$

Both products are absolutely convergent and nonzero. Expanding the
real logarithms of their moduli gives

$$
\Delta_\sigma
=\sum_{v\notin Q}\sum_{m\ge1}
\frac{1-\Re(a_v^m)}{m q_v^{m\sigma}}
\ \ge\ \frac{1-\Re a_w}{q_w^\sigma}
\ \ge\ \frac{|1-a_w|^2}{2q_w^\sigma}
\quad(w\notin Q).
\tag{3}
$$

Indeed the terms are nonnegative and $|a_w|^2\le1$. Thus
**$\Delta_2=0$ if and only if $a_v=1$ for every retained $v$**.
In particular equality of moduli at 2 forces equality of the complex
Euler products on the whole half-plane. The identity theorem applied
to $h_L$ and $uP_QD.\mathrm{value}$ on $U$ proves the strip identity.
No division by $u$ at a strip zero occurs. For $Q=\varnothing$, $u=1$
and $U=\Omega$, this gives the full supplier of §1 if attained for
each represented $K$.

The source uses a version without logarithms. Write $f_v,g_v$ for
the candidate and the trivial factors at 2. At a retained place put
$r=q_v^{-2}$. Then

$$
|1-a_vr|\ge 1-r\Re a_v\ge 1-r>0,
$$

so $|f_v|\le |g_v|$ with equality only if $\Re a_v=1$, hence $a_v=1$.
For every finite product indexed by $T$ containing $w$, compare the
products over $T\setminus\{w\}$ and multiply by $|f_wg_w|$. In the limit
this gives $|f(2)|\,|g_w|\le |P_Q(2)\zeta_K(2)|\,|f_w|$. Attainment and
nonvanishing give the reverse local inequality. This argument needs
the Euler expansions only along the real samples, including 2.

**A finite-order margin.** Suppose the retained coefficients are values
of a character on a finite ray class group of exponent $e\ge2$.
Take a finite generating set of prime ideals outside $Q$ with norms at
most $B$. Take the finite support of the modulus to be $Q$, so ideals prime
to it are generated multiplicatively by retained primes, and their
classes generate the finite group. If the character is nontrivial, one
generator has value an $e$-th root of unity different from 1. Equation
(3) gives

$$
\Delta_2\ \ge\ \frac{1-\cos(2\pi/e)}{B^2}.
$$

A certified strict upper bound below this number suffices. For the
trivial group all coefficients are already one. For a character that
does not factor through such a finite group, the attainment test still
applies without this margin.

**Without local labels.** A second sufficient test uses only values.
Fix $Q,u,U$ and a finite set of actual candidates holomorphic on $U$.
Suppose that along distinct real $r_j\downarrow2$ some candidate, allowed
to vary with $j$, equals $u(r_j)P_Q(r_j)\zeta_K(r_j)$. One candidate
recurs infinitely often. Analytic uniqueness at 2 gives the identity
throughout $U$. The same argument works entirely inside $S$ if the
comparisons there use the continuation and accumulate inside $S$.

## 3. One cofinal tower suffices

Enumerate the monic irreducible polynomials in $\mathbb Z[X]$ of positive
degree. In a fixed algebraic closure, let $E_n$ be the splitting field of
the product of the first $n$ polynomials. Write $Z_n=\zeta_{E_n}$.
This route uses the classical continuation of the tower zeta functions.
Every number field $K$ embeds into every sufficiently late $E_n$ by
choosing a primitive element and multiplying it by an integer to make it
integral. Such an embedding preserves ideal norms and hence the
continued zeta function by (2) and uniqueness.

Each $E_n/\mathbb Q$ is finite Galois, so $E_n/K$ is Galois for the
embedded copy of $K$, even when $K/\mathbb Q$ is not. By the
[Aramata–Brauer theorem, Lemke Oliver, Thorner and Zaman, Lemma 5.2](https://arxiv.org/pdf/2012.14422#page=18),
$Z_n/\zeta_K$ extends to an entire function. Thus on $S$,

$$
\operatorname{ord}_\rho Z_n\ge \operatorname{ord}_\rho\zeta_K
\qquad(K\hookrightarrow E_n).
\tag{4}
$$

This uses divisibility only for Galois extensions. It gives the same
inequality between consecutive stages. In particular every literal zero
persists at **all sufficiently late stages**.

Consequently one can apply §2 just for unboundedly many $n$, with a
selected candidate over $E_n$ at each successful stage. For a given
$d,\rho$, choose such a stage after $K$ embeds. Then (4) and the
normalized strip identity give $h_{L_n}(\rho)=0$. This route need not
produce a selected trivial character over $K$ itself. It proves (1)
conditional on the stated tower matches.

## 4. An equivalent test with no Hecke labels

For $n\ge3$ let $C_n$ be the closed rectangle
$1/n\le\Re s\le1-1/n$, $|\Im s|\le n$. Choose a positively oriented
rectangle $\Gamma_n$ enclosing $C_n$ in its interior, contained with its
interior in $C_{n+1}$, with no $Z_n$ zero on its boundary. There are
only finitely many $Z_n$ zeros on $C_{n+1}$, so a small movement of
each side suffices. Make these choices independently of $H$.

For a finite set $B\subset H.\mathrm{Object}$ put
$G_B(s)=\prod_{L\in B}h_L(s)$, allowing $G_\varnothing=1$. Define

$$
M_n=\frac{1}{2\pi i}\oint_{\Gamma_n}\frac{Z_n'(s)}{Z_n(s)}\,ds,\qquad
T_{n,k}(B)=\frac{1}{2\pi i}\oint_{\Gamma_n}
s^kG_B(s)\frac{Z_n'(s)}{Z_n(s)}\,ds .
$$

**Exact criterion.** The following statement is equivalent to (1).

$$
\forall N\ge3\quad\exists n\ge N\quad
\exists B\subset H.\mathrm{Object}\ \text{finite}\quad
\forall\,0\le k<M_n,\qquad T_{n,k}(B)=0.
\tag{5}
$$

**Proof.** Write $\rho_1,\ldots,\rho_r$ for the distinct interior
zeros of $Z_n$ with positive multiplicities $m_i$. The
[residue theorem and argument principle](https://people.math.harvard.edu/~ceur/notes_pdf/Eur_ComplexAnalysis_Notes.pdf#page=11)
give $M_n=\sum_i m_i$ and

$$
T_{n,k}(B)=\sum_{i=1}^{r}m_i\,\rho_i^k G_B(\rho_i).
$$

If (1) holds, apply it to a literal presentation of $Z_n$ and each
$\rho_i$. Collect one witness per point in $B$. Every term vanishes.
In fact every stage works with $|B|\le r$. For $r=0$, take $B$ empty.

Conversely, from (5) take the first $r\le M_n$ equations. The
Vandermonde determinant is $\prod_{i<j}(\rho_j-\rho_i)\ne0$, so each
$m_iG_B(\rho_i)=0$. Hence some $L\in B$ vanishes at each $\rho_i$.
For arbitrary $d,\rho$ as in (1), choose $N$ large enough for both
$K\hookrightarrow E_N$ and $\rho\in C_N$. Use (5) beyond $N$. By (4)
$\rho$ is among the interior zeros just covered. Take its witness
and retain the original strip condition. This proves (1).

**Checks.** A double zero contributes $2G_B(\rho)$ to $T_{n,0}$.
Only one vanishing selected factor is needed there. Two distinct
simple zeros with readings $1,-1$ cancel in $T_{n,0}$, while their
contribution to $T_{n,1}$ is $\rho_1-\rho_2\ne0$. Thus the $k=0$ equation
alone can miss a failed cover. The integrals never divide by $G_B$.
Even boundary zeros of $G_B$ are harmless.

The test uses finitely many **exact** identities per stage. It gives
no finite stopping rule for the unbounded quantifier. For example, a
test family with one constant value $1/2$ repeated under infinitely
many labels can make all the moments at a fixed stage arbitrarily
small by increasing $|B|$, while covering no zero.

**Version using only represented continuations.** To avoid the external
tower inputs, list the represented field isomorphism classes, with
repetitions if necessary. There are at most countably many by the
polynomial description above. Choose a supplied continuation $D_j$ per
class. Replace $Z_n$ throughout §4 by $\prod_{j\le n}D_j$ on $S$.
Each product is holomorphic and nonzero somewhere by continuation
from the convergence region. Each of its zeros belongs to at least
one factor, so the forward direction applies (1) to that factor.
Persistence follows by multiplication. The reverse direction and the
moment calculation are unchanged. This formulation needs neither
all-field continuation nor a zeta quotient theorem.

## 5. How many selected objects are needed?

**If (1) holds, the least size of a subfamily still covering the marks
is countably infinite.** In fact infinitely many labels are needed in
every disc centered on the critical line. This paper result uses the
classical cyclotomic continuations. It does not locate any individual
zero on the line.

For the upper bound, the union of the literal strip zeros is countable.
Each represented field contributes finitely many points on each $C_n$,
and isomorphic fields give the same strip function. Choose one witness
per distinct point. Equivalently, take the union of the finite sets in
(5) along successful stages tending to infinity.

For the lower bound fix an open disc $B$ centered at $1/2+it$ with
$\overline B\subset S$. We show that as primes $q$ tend to infinity,
**all but $o(q)$ nonprincipal characters modulo $q$ have a zero in $B$.**

For $1\le a<q$ and $\sigma=\Re s>0$ put

$$
w_{q,a}(s)=a^{-s}+\sum_{m\ge1}\big((mq+a)^{-s}-(mq)^{-s}\big).
$$

The difference is bounded in modulus by $|s|a(mq)^{-1-\sigma}$ by
integration along the real interval. On compact subsets of this
half-plane the sum converges locally uniformly and
$w_{q,a}(s)=a^{-s}+O(q^{-\sigma})$ uniformly in $a$. For nonprincipal
$\chi$, summing against $\chi(a)$ cancels the subtraction terms.
First for $\sigma>1$ and then by analytic continuation we get

$$
L(s,\chi)=\sum_{a=1}^{q-1}\chi(a)w_{q,a}(s).
$$

In particular $|L(s,\chi)|\le C_B q$ throughout $B$. Choose a bounded
connected open set $V$ containing 2 with closure in $\{\Re s>1/2\}$
and meeting $B$. On $V$, [character orthogonality](https://dlmf.nist.gov/27.8#E6)
gives

$$
\frac1{q-1}\sum_{\chi\ne\chi_0}|L(s,\chi)|^2
\ \le\ \sum_{a=1}^{q-1}|w_{q,a}(s)|^2
\ \ll_V\ \sum_{a\ge1}a^{-2\sigma}+q^{1-2\sigma}\ \ll_V\ 1 .
$$

Here we added the principal character only in the finite sum of squares
of the transforms of $w$. The last bound uses the fixed margin from $1/2$.

Suppose that at least $\delta q$ nonprincipal characters have no zero in
$B$ along an infinite sequence of primes, for some $\delta>0$. Integrate
the bound over $V$ and choose one of those characters $\chi_q$ at each
prime with $\int_V |L(s,\chi_q)|^2\,dA(s)$ uniformly bounded.
The submean inequality gives local boundedness on $V$. By
[Montel's theorem](https://people.math.harvard.edu/~ceur/notes_pdf/Eur_ComplexAnalysis_Notes.pdf#page=17)
a subsequence of $L_q=L(\cdot,\chi_q)$ converges locally uniformly on $V$
to a holomorphic $F$. The Euler product gives
$|L_q(2)|\ge\prod_p(1+p^{-2})^{-1}>0$. Thus $F$ cannot vanish throughout
$B\cap V$. Choose a disc $W$ with closure in $B\cap V$ on which $|F|$
is bounded below by a positive constant. Then $|L_q|$ is uniformly
bounded above and away from zero there for all sufficiently late terms.

Since $B$ is simply connected and $L_q$ has no zero there, form

$$
g_q(s)=\exp\!\left(\frac{\log L_q(s)}{\log q}\right)
$$

using any holomorphic logarithm. The bound
$|g_q|\le(C_B q)^{1/\log q}$ allows a further Montel subsequence on $B$.
Its limit $g$ satisfies $|g|=1$ throughout $W$, so $g$ is constant of
modulus 1 throughout $B$.

Every nonprincipal character of prime modulus is primitive. Its
[functional equation](https://dlmf.nist.gov/25.15#E5), conjugation and
the unit modulus of the root number give, with parity $b\in\{0,1\}$,

$$
|L_q(s)|=(q/\pi)^{1/2-\sigma}
\left|\frac{\Gamma((1-s+b)/2)}{\Gamma((s+b)/2)}\right|
|L_q(1-\overline s)|.
$$

Take a fixed $s$ in the reflection of $W$ across the line. It lies
in $B$ and $\sigma<1/2$. The gamma ratio stays between two positive
constants for either parity. Raising to the power $1/\log q$ and
passing to the limit gives $|g(s)|=\exp(1/2-\sigma)>1$, a contradiction.

By the [cyclotomic factorization, Theorem 19.15](https://math.mit.edu/classes/18.785/2016fa/LectureNotes19.pdf#page=10),

$$
\zeta_{\mathbb Q(\zeta_q)}(s)=\zeta(s)\prod_{\chi\ne\chi_0\bmod q}L(s,\chi).
$$

The trivial primitive factor is $\zeta(s)$, including its factor at $q$.
There are no poles in $B$. Hence every such disc contains a literal
zero. Take disjoint smaller discs centered on the line inside a compact
subdisc of $B$. They give infinitely many **distinct** literal zeros
in that compact set. Each [strip-family object](../The_end_of_rh/TheEndOfRH/Core/Family.lean#L41-L51)
is holomorphic on $S$ and nonzero somewhere there, so has only finitely
many zeros in that set. No finite list can work. In particular the
finite sets allowed in `EulerSamples` must be allowed to vary across fields.

## 6. Euler source and remaining input

The three Euler files use `Secondgen.Admission.OddURH.WX02`. [Worker 1](https://github.com/randogelist/test/actions/runs/50554145257/job/155989718909)
built `URHWXDedekindScope` at `a5a48afa37` with exit code 0.
The finite-order margin, general multiplier $u$, tower, contour and
cardinality arguments are on paper only.

| File | Checked construction |
|---|---|
| [URHWXDedekindEuler.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindEuler.lean) | `ideal_sum`, `full_euler` and `trivial_euler` derive (2) and the finite deletion formula. `one_value` compares products at 2 as in §2. |
| [URHWXDedekind.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekind.lean) | `EulerSamples.of_one_value`, `EulerSamples.identify`, `full_samples_iff`, `EulerRealization.witness` and the selected applications below. |
| [URHWXDedekindScope.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindScope.lean) | `trivial_samples`, `corrected_residue` and the `Scope` examples below. |

**Euler product proof.** In the project definition of the series,
divergence gives value zero. The [nonzero right residue](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/NumberField/DedekindZeta.lean#L63-L79)
therefore gives summable real arguments arbitrarily close to 1 from
above. Monotonicity in the real part gives absolute convergence at
any specified $s$ with $\Re s>1$. Group by norm, taking the zero ideal's
term to be zero. After deleting the multiples of $Q$ the sum is
$P_Q(s)\zeta_K(s)$. Indeed multiplication by a new prime ideal $v$
bijects the surviving ideals with the surviving multiples of $v$ and
multiplies each term by $q_v^{-s}$. Subtract that sum. As $Q$ increases
over all finite sets, every proper ideal drops out. Dominated convergence
leaves the unit term 1, so $\zeta_K(s)\ne0$ and $1/P_Q(s)\to\zeta_K(s)$.
Changing finitely many local factors to 1 gives the stated partial product.

**What to supply.** For each $K$ admitting a continuation, provide a finite
set $Q$ of omitted primes, a connected open $U\subseteq\Omega$ containing
$S$ and 2, and a finite set $A$ of actual selected labels with values
holomorphic on $U$. Arbitrarily close to 2 from above, some $L\in A$
must have value equal to the omitted Euler product. This is
`EulerRealization selectedFamilies.hecke`. The label can vary from sample
to sample. The single-value route instead supplies a fixed candidate,
its Euler expansion for real $r\ge2$ with coefficients of modulus at most
one, and attainment at 2. In both routes the source uses $u=1$.

One recurring label agrees on $U$ by uniqueness. For each literal $d$
the resulting $L$ works for **all** its strip marks, in fact
$h_L(\rho)=0\iff d.\mathrm{val}(\rho)=0$ on $S$. This uses the
nonvanishing of $P_Q$ there. With $Q=\varnothing$ and $U=\Omega$,
`full_samples_iff` identifies the criterion with `TrivialHeckeValues H`
in both directions. The reverse uses a singleton set of candidates.
The general `EulerRealization` is sufficient for (1). The contour
criterion in §4 and the grid criterion below are each equivalent to (1).

**Where the result enters.** Given `h : WX02.EulerRealization selectedFamilies.hecke`,
the applications in the parent namespace are

```lean
WX02.selected_h2 h
WX02.selected_providers h1 h h3
WX02.selected_root h1 h h3 h4 h5 h6 h7
```

The first applies `literalCover_iff_trivialSector` to `h.sector`. The
second fills [`DownwardProviders.dedekind`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCanonical.lean#L28-L31)
with this same proof. The provider is the first argument of
[`selected_urh_of_images`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXImage.lean#L121-L134) in `R_IMAGE`.
The last line supplies exactly `h2` to
[`selected_b_tier_root`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBTier.lean#L52-L62) in `R_READOUT`.
With [WX-01](URH_WX01_PRELEAN.md), `(WX02.selected_h2 h).trans h1`
preserves the same point into Grand. [WX-03](URH_WX03_PRELEAN.md)
supplies a separate product contract for the finite Hecke family.

### Why the selected supplier remains open

[`RHAX00_FAMILY_DATA`](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L17)
fixes [family data](../The_end_of_rh/TheEndOfRH/Providers/Coverage.lean#L10-L19).
The literal override fixes the source. It gives no assignment of
trivial characters, values, or even individual zeros to selected
general Hecke objects. The [legacy cover](../The_end_of_rh/Attachments/LegacyUniversalAxioms/DedekindRH/Axioms.lean#L12-L13)
already assumes the desired implication and is unused.

* **Positive control.** The independent `trivialHeckeSector` supplies
  `FullSamples` for all represented fields. This verifies the shape of
  the construction on its own carrier. Identifying that carrier's marks
  in $H$ remains the task.
* **A missing analytic link.** Give an auxiliary family one label per
  literal $d$, value 1 on $S$ and $d.\mathrm{val}$ elsewhere. This obeys
  the strip signature and gives every full right Euler product.
  `Scope.disconnected_no_realization` uses the [rational field](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHField.lean#L31-L38)
  to rule out even the finite-deletion realization. Indeed equality
  with 1 on $S$ would extend to $\Omega$ and contradict the nonzero
  corrected residue. `Scope.right_products_cover_iff` separates the
  zero-existence issue. A cover theorem for every such right-product
  family is equivalent to there being no literal strip zero. On paper
  [the Riemann zeta zeros](https://dlmf.nist.gov/25.10) already refute that
  conclusion. Moreover `Scope.other_six` keeps all six other abstract
  `R_READOUT` inputs. Use this auxiliary family for general Hecke and
  motivic objects, a Grand object with no marks, zero measures for
  both readouts and the genuine one-factor finite Hecke sector for H-03.
  `Scope.no_cover_of_literal_zero` retains the strip zero as an explicit
  argument. The example changes no selected data.
* **A supremum without attainment.** Even genuine unitary characters can
  miss a fixed mark. Fix a strip zero $\rho_*$ of the Riemann zeta
  function. For each represented $K$ choose nonzero real $t_j\to0$
  with $\zeta_K(\rho_*+it_j)\ne0$. Isolated zeros allow this choice.
  Take just the functions $\zeta_K(s+it_j)$ for all these fields and
  shifts. These are [unitary norm twists](https://math.berkeley.edu/~apaulin/NumberTheoryNotes.pdf#page=95)
  with coefficients $q_v^{-it_j}$ and poles at $1-it_j$ outside $S$.
  For each $K$ their moduli at 2 approach the full upper bound and
  their strip values converge locally uniformly to $\zeta_K$. Every
  label misses $\rho_*$. Thus even this approximation cannot supply (1).

## 7. Exact strip test in revision 5

[BX-15, §34.1](https://github.com/randogelist/attack-on-stokes/blob/f1d8795b17b6b3de4e41ac90ebd942c335fe8565/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L5203-L5260)
allows the Hecke witness to depend on the zero. The new PreLean target
`OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindBoxes`
prepares both directions for literal $d$ and arbitrary $H$. Its only
project dependency through the grid module is `URHWXTrivial` and its
imports. It does not depend on the Euler construction.

Fix $f=d.\mathrm{val}$ and the box $C_k$ of §4, with $k\ge3$. At level
$n\ge1$ subdivide both coordinate intervals into $n$ equal parts.
Use all $(n+1)^2$ vertices, including both endpoints of each interval.
The test `GridMatches H` asks for a **finite set $A$ of labels for this
pair $(d,k)$**, such that for arbitrarily large $n$ every vertex $z$
simultaneously satisfies

$$
n|f(z)|^2\le 1
\quad\Longrightarrow\quad
\exists L\in A,\qquad \log(n+2)\,|h_L(z)|\le 1 .
\tag{6}
$$

This is (34.2) with the source inequality squared. For positive integral
$n$, $\log(n+2)>1$, so the sentinel 1 cannot pass. An empty set $A$
can succeed only when no vertex triggers the premise at the successful
levels. Level zero has no effect on either limiting quantifier.

**From a cover to all sufficiently fine grids.** Near a zero $x$ of
order $m\ge1$ use $f(z)=(z-x)^m u(z)$ with $u(x)\ne0$. Nontriviality
on the connected strip excludes an identically zero germ. A covering
label satisfies $h_L(z)=(z-x)v(z)$ with $v$ continuous at $x$. A local
bound $C$ for $|v|^m/|u|$ gives $|h_L|^m\le C|f|$ even at $x$. Thus

$$
\big(\log(n+2)|h_L(z)|\big)^{2m}
\le C^2\log(n+2)^{2m}|f(z)|^2\le n|f(z)|^2
$$

eventually on this neighborhood. The last step uses
$\log(n+2)^{2m}/n\to0$. At a nonzero point the premise eventually
fails throughout a neighborhood. Compactness combines these neighborhoods
by finite union of their labels. This proves the implication on the
entire box for all sufficiently large $n$, with no uniform bound on
multiplicities across boxes.

**From successful grids to the exact mark.** For $x\in C_k$ with $f(x)=0$,
round each coordinate down to a vertex $w_n$. On $[a,b]$ the index is
$\lfloor n(x_{\rm coord}-a)/(b-a)\rfloor$, including index $n$ at $b$.
Then $|w_n-x|\le (1-2/k+2k)/n$. Differentiability gives
$n|f(w_n)|^2\to0$. Hence (6) applies along arbitrarily late successful
levels. One $L$ recurs since $A$ is finite. If $|h_L(x)|>0$, continuity
would force $\log(n+2)|h_L(w_n)|\to\infty$, contradicting those readings.
Thus $h_L(x)=0$. Every strip point lies in some $C_k$, so this recovers
the original complex point and its original strip inequalities.

| Grid module | Role |
|---|---|
| [URHWXDedekindGrid.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindGrid.lean) | `Grid.local_power` and `Grid.uniform_of_cover` give the forward estimate. `Grid.Frequent.witness` handles any mesh with the stated distance bound. |
| [URHWXDedekindBoxes.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindBoxes.lean) | `Grid.boxMesh` constructs the vertices. `grid_iff_cover` and `eventual_grid_iff_cover` handle the two refinement quantifiers. |
| [URHWXDedekindGridScope.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindGridScope.lean) | `EulerRealization.grids` compares the two routes. `GridScope` tests both the off-strip and finite-set requirements. |

**Checks on the hypotheses.** Keep every literal value on $S$ and set
the given total functions to zero off $S$. They still cover every
mark, so they pass the eventual grid test. Those total functions vanish
near 2 and are nonzero somewhere in $S$. They cannot be holomorphic on
a connected open set containing both. This separates the grid condition
from `EulerRealization` on the family signature.

For the finite-set requirement take constants $h_j(z)=1/(j+1)$. The
moving singleton $\{n\}$ passes everywhere since $\log(n+2)\le n+1$.
No constant has a zero. The source $f(z)=z-1/2$ on $C_3$ therefore
defeats every fixed finite list. This check needs no zeta-zero input.

**Selected application.** In [§41.4](https://github.com/randogelist/attack-on-stokes/blob/f1d8795b17b6b3de4e41ac90ebd942c335fe8565/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L6008-L6046)
use `WX02.selected_grid_h2 t` for `h2` given
`t : WX02.GridMatches selectedFamilies.hecke`. Use
`(WX02.selected_grid_h2 t).trans h1` for `hD`. The provider and readout
applications are `WX02.selected_grid_providers h1 t h3` and
`WX02.selected_grid_root h1 t h3 h4 h5 h6 h7`. The other inputs are unchanged.
These modules use exact readings. The perturbation estimate in §34.1
remains on paper. There is no finite stopping rule for the cofinal test.

**Outstanding WX-02 / WX-I02.** Prove (6) with fixed finite lists of
actual selected labels at each $(d,k)$, supply the Euler matches of §6,
or give another same-point construction. The equivalence alone supplies
no such lists. [Worker 1](https://github.com/randogelist/test/actions/runs/50554578784/job/155991068104) checked the grid modules at `ea608b24f7`.

## 8. Separate the primitive Dirichlet zeros

The declarations are in `WX02.Tower`. Write $T_n$
for the literal Dedekind continuation of the cyclotomic field of level
$n!$ from [WX-03](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Cyclotomic.lean). Call a point of $S$
*shared* if at least one primitive Dirichlet $L$-function vanishes there.
For any strip family $H$, `reduced_iff` gives the following target.

$$
\operatorname{ZeroCover}(\mathrm{literal\ Dedekind},H)
\iff \operatorname{Diagonal}(H)\ \land\ \operatorname{ResidualBoxes}(H).
\tag{7}
$$

Both tests use (6). In this section $r$ denotes the refinement index
in (6), and $n$ denotes the index of the cyclotomic field.

| Test | Source and box | Choices made before taking arbitrarily large successful $r$ |
|---|---|---|
| `Diagonal H` | For arbitrarily large $n\ge3$, test just $T_n$ on $C_n$. | A finite set of actual $H$ labels for this $n$. |
| `ResidualBoxes H` | For each literal $d$ outside `Captured` and each $C_k$, test $d$ on $C_k$. | One $n$ and a finite set of actual $H$ labels. The test may also use $T_n$ as a single extra label. |

**Why the diagonal works.** The positive-level cyclotomic product in
WX-03 includes the primitive character underlying each character of that
level. In the strip the Euler corrections for a change of level are
nonzero, since $|\chi(p)p^{-s}|<1$. Thus `stage_iff` gives

$$
T_n(s)=0\iff
\exists\,\chi\ \mathrm{primitive},\qquad
\operatorname{cond}(\chi)\mid n! \quad\text{and}\quad L(s,\chi)=0 .
$$

Each shared point belongs to $C_n$ and is a zero of $T_n$ for every
sufficiently large $n$. For example, conductors 3 and 4 both divide
$4!=24$, whereas 4 does not divide $3!=6$. Pick one successful $n$
after both the box and conductor requirements hold. At that fixed $n$,
`Grid.Frequent.witness` gives an actual $H$ label at the original point.
Conversely a cover of the primitive marks gives the §7 estimate for
every $T_n$ on $C_n$. This is `diagonal_iff`. As a stronger sufficient
input, `diagonal_of_omissions` allows a single actual label matching
$T_n$ up to finite Euler omissions at each of arbitrarily late stages.

**Why one extra label suffices.** Fix $d$ and $C_k$. Analyticity and
nontriviality in the connected strip give only finitely many zeros of
$d$ in this compact box. For every shared one, choose a primitive
witness. One sufficiently large $n$ works for all those conductors.
If the other zeros have actual $H$ witnesses, the augmented family now
covers the box. In fact `Outside.stable` gives the whole-box estimate
at every sufficiently late $n$, with a finite label set for each $n$.
In reverse, at an unshared zero the extra label cannot vanish. A grid
witness must then come from $H$. This proves `outside_iff_remainder`
even when one $d$ has both kinds of zeros. Allowing $n$ to change with
$r$ would lose the fixed finite family needed in this argument.

The auxiliary label `none` in `augmented H n` denotes $T_n$. It never
enters the selected family. At shared zeros the diagonal supplies the
actual label. In the other direction the full cover implies the diagonal
by [`WX03.Cyclotomic.primitive_cover`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Rational.lean).
This yields `split_iff` for all boxes.

**Removing an entire source.** `Captured d` means one $n$ works for all
strip zeros of $d$ at once. Its box tests follow for every $H$ using
only $T_n$, so (7) can omit this $d$. The source includes every
presentation of a full cyclotomic field and every degree-one field.
For a general continuation $D$ over $K$, let $A$ be a finite product
of Dirichlet $L$-functions and $B$ holomorphic away from 1. Assume
right-half-plane Dirichlet expansions with fixed coefficients $a,b$
for $A,B$, respectively. Set

$$
c=\operatorname{idealCounts}_K * b - a
$$

with Dirichlet convolution. The [BX-16 test](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeSamples.lean)
on $c$ asks for arbitrarily large positive $N$ satisfying

$$
\left|\sum_{i=1}^{N}\frac{c(i)}{i^{3+2N}}\right|
   \le (N+1)^{-(3+2N)} .
$$

By `finite_iff_odd` this is equivalent to $D(s)B(s)=A(s)$ at
arbitrarily large odd arguments $s=3+2j$. The ideal series is used
only for $\Re s>1$. Its summability there follows from `WX02.zeta_ne_zero`
and the zero value assigned to a nonsummable series. Coefficient
uniqueness gives the identity throughout that half-plane, then
`cross_identity` continues it away from 1. Every strip zero of $D$
is a zero of $A$, including at zeros of $B$. The finitely many factors
of $A$ fit in one factorial level. No cancellation at a zero is needed.
When $B$ is also a character product, `captured_of_odd` supplies both
expansions. A single finite sample cannot certify this cofinal test.

| PreLean source | Main declarations |
|---|---|
| [URHWXDedekindCyclotomic.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindCyclotomic.lean) | `level_iff`, `Shared.persists`, `diagonal_iff` |
| [URHWXDedekindRemainder.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindRemainder.lean) | `finite_box_zeros`, `Outside.stable`, `split_iff`, `Diagonal.captured` |
| [URHWXDedekindClearing.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClearing.lean) | `captured_of_finite`, `captured_of_odd`, `captured_cyclotomic`, `captured_degree_one` |
| [URHWXDedekindSplit.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindSplit.lean) | `reduced_iff`, `checks_iff`, `selected_reduced_h2`, `selected_checks_h2` |

**Selected application.** Put $H=F.\mathrm{hecke}$. Given
`hχ : Diagonal H` and `hr : ResidualBoxes H`, `selected_reduced_h2 hχ hr`
fills the original slot. Equivalently `Checks H` allows each given
continuation to supply either the coefficient test or its box tests.
No all-field existence hypothesis is added. `selected_reduced_root`
keeps `h1` and `h3` through `h7`. The separate `selected_shared_of_orders`
uses [WX-05](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Orders.lean) with WX-03's remaining finite
Hecke lists, the Hecke-to-Grand cover, Grand reflection, Grand image
and motivic order cases still explicit.

**Open.** For the fixed selected general Hecke family, both the diagonal
estimates and the remaining box estimates still need suppliers.
`diagonal_family` checks the construction on the auxiliary cyclotomic
family alone. The [joint check](URH_WX_NATIVE.md) included `URHWXDedekindSplit`.

## 9. One sequence of finite circle tests for all represented fields

The [revision 7 contract](https://github.com/randogelist/attack-on-stokes/blob/df0d44a29815b2d24869e191a767602b1573a24f/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4891-L4907)
still asks for a selected Hecke label at the original point. This
version of §4 uses only the supplied continuations. It requires no
Galois tower, zeta quotient theorem or all-field continuation hypothesis.
The source and circles are chosen before the target family $H$.

**Enumerating the source.** For a presentation over $K$, take the
minimal polynomial over $\mathbb Q$ of a power-basis generator. Two
equal polynomials give a $\mathbb Q$-algebra equivalence. Restriction
to the rings of integers transports ideals and their quotient rings,
so it preserves the absolute norm and the number of ideals of each
norm. The series agree to the right of 1. Uniqueness of continuation
then gives equality throughout $\mathbb C\setminus\{1\}$.

Enumerate the rational polynomials that occur in a presentation,
allowing repetitions. Select one already represented function $D_j$
per entry. This list is nonempty by the rational field. Every literal
$d$ agrees with some $D_j$ away from 1. The unrestricted value at the
pole is why `entry_spec` uses equality on the punctured plane. These
choices are noncomputable.

At stage $n\ge3$ use the box $C_n$ and the analytic function

$$
P_n(z)=\prod_{j=0}^{n}D_j(z).
$$

It is nonzero at 2, so the identity theorem excludes a zero germ at
any strip point. Every strip zero of $P_n$ belongs to an actual factor.
Conversely, if $d(\rho)=0$ in the strip, then $\rho\in C_n$ and
$P_n(\rho)=0$ for every sufficiently large $n$. No claim that $P_n$
is itself a field zeta function is needed.

**The test.** Cover $C_n$ by finitely many open disks with closures
inside $S$ and $P_n$ nonzero on each boundary. Isolated zeros give
such a disk around every point and compactness gives a finite cover.
Disks may overlap. On each circle $\gamma$ use the functional

$$
R_\gamma(q)=\frac{1}{2\pi i}
  \oint_\gamma \frac{P_n'(z)}{P_n(z)}q(z)\,dz,
\qquad M_\gamma=R_\gamma(1).
$$

For **arbitrarily large $n$**, find **one finite set $B$ of actual
labels** that works on every circle at that stage. Put
$G_B(z)=\prod_{L\in B}h_L(z)$. Require

$$
R_\gamma(G_B(z)z^k)=0
\qquad (0\le k<M_\gamma).
\tag{8}
$$

The integer $M_\gamma$ is obtained from the source alone. If it is
zero there are no target readings on that circle. The denominator
contains only the source, so a target zero on the circle is harmless.
Each stage uses a finite number of exact integrals. There is no
numerical stopping rule for the outer quantifier.

**Why it works.** Near a zero $x$ of order $m$ write
$P_n(z)=(z-x)^m u(z)$. Patch the quotient at $x$ by its analytic
unit. The logarithmic derivative on the circle splits into
$m/(z-x)$ and the logarithmic derivative of the remaining function.
Cauchy's formula gives $m q(x)$ for the first contribution. Remove
each distinct zero in turn. The final holomorphic integrand has
integral zero. Thus for every multiplier holomorphic on the closed disk

$$
R_\gamma(q)=\sum_{j=1}^{r} m_j q(x_j),\qquad
M_\gamma=\sum_{j=1}^{r}m_j\ge r.
$$

The first $r$ equations in (8) form a Vandermonde system on the
distinct $x_j$. Its unknowns $m_j G_B(x_j)$ all vanish. Since each
$m_j>0$, some label in $B$ vanishes at each $x_j$. Every literal
strip zero eventually lies in the boxes and persists in the products,
so a single sufficiently late successful stage recovers its witness.

In the forward direction, collect a witness for every distinct source
zero in the union of the closed disks. This union is compact in $S$,
so the list is finite and also handles any zeros beyond the box.
Every stage then passes. The union of the lists over all stages is
countable, proving `countable_iff` even when the carrier of $H$ is
uncountable. This leaves room for the infinite-label requirement in §5.

**Checks.** On the radius-two circle about zero, $P(z)=z^d$ and
$G(z)=z$ pass for every $d$, including $d=0$. For $P(z)=(z-1)(z+1)$
and $G(z)=z$, the two target readings are 0 and 2. The constant
moment alone misses the failure at both zeros.

| Lean source | Main declarations |
|---|---|
| [URHWXDedekindEnumeration.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindEnumeration.lean) | `Prefix.counts_eq`, `continuation_eq` and `entry_spec` |
| [URHWXDedekindPrefix.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindPrefix.lean) | `Prefix.persists` and `grids_iff` apply (6) to one product on one box per stage |
| [URHWXDedekindCircle.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindCircle.lean) | `Circle.read_remove` and `weighted_sum` give the disk integral formula |
| [URHWXDedekindMoments.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindMoments.lean) | `Circle.pass_iff` recovers the zeros from the power moments |
| [URHWXDedekindDisks.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindDisks.lean) | `Prefix.finite_disks`, `moments_iff`, `moments_iff_grids` and `countable_iff` |
| [URHWXDedekindContour.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindContour.lean) | `Circle.power_pass`, `cancellation` and the selected applications |

**Remaining supplier.** `WX02.Prefix.selected_moment_h2` takes
`Moments selectedFamilies.hecke`. The equivalent `selected_prefix_h2`
takes `Grids selectedFamilies.hecke` with independent mesh refinements.
`selected_moment_providers` and `selected_moment_root` keep the other
contracts unchanged. `selected_shared_of_moments` retains the Hecke
to Grand cover, remaining WX-03 lists, Grand reflection and image,
and motivic order cases. `trivial_moments` applies to the separate
literal sector. Finding the actual selected lists and proving (8)
remains open. The [joint check](URH_WX_NATIVE.md) included `URHWXDedekindContour`.

## 10. Identify the trivial class character at the Minkowski cutoff

Suppose a selected label has a standard Dirichlet series over the
represented field $K$. If the standard comes from a character of the
ordinary ideal class group, a finite sum detects whether this is the
trivial character. This hypothesis excludes general ray class characters
and arbitrary infinity types. Finite Euler omissions are allowed in
the strip comparison **after** testing the standard.

Write $d=[K:\mathbb Q]$, $r_2$ for the number of complex places,
$D_K$ for the discriminant and $h$ for the class number. Put

$$
B=\max\left(1,\left\lfloor
  (4/\pi)^{r_2}\frac{d!}{d^d}\sqrt{|D_K|}
\right\rfloor\right),\qquad \delta=\frac{h}{B^2}.
$$

For a character $\chi$ let $a_\chi(n)$ be the sum of $\chi([I])$
over nonzero integral ideals of norm $n$. Thus $a_1(n)$ counts ideals
for $n\ge1$. Write $P_N(a)=\sum_{n=1}^N a(n)/n^2$. The test is

$$
|P_B(a_1)| < |P_B(a)|+\delta.
\tag{9}
$$

**Separation.** For $a=a_\chi$, (9) holds exactly when $\chi=1$.
The same margin works at every $N\ge B$ and for the complete
absolutely convergent series at $s=2$.

Indeed, take any finite set of nonzero integral ideals containing
all those with norm at most $B$. Group their weights $(NI)^{-2}$ by
class $C$ and call the totals $W_C$. Mathlib's
[Minkowski bound](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/NumberField/ClassNumber.lean)
gives one ideal of norm at most $B$ in every class. Thus
$W_C\ge b=B^{-2}$. Every character value has modulus one. For
$\chi\ne1$, translating the sum over classes by any $A$ with
$\chi(A)\ne1$ gives $\sum_C\chi(C)=0$. Hence

$$
\left|\sum_C W_C\chi(C)\right|
=\left|\sum_C (W_C-b)\chi(C)\right|
\le\sum_C W_C-hb.
$$

Taking all norms through $N$ proves the finite bound. Passing to the
limit over finite sets proves the full bound. Absolute convergence
for $\Re s>1$ follows by comparison with the same ideal sum for the
trivial character. Grouping by norm gives the ordinary series and
uniqueness determines every positive coefficient. The index zero
plays no role. No tail estimate enters (9).

**Strictness and errors.** For two classes with weights $1,1/4$ and
$B=2$, the two moduli are $5/4$ and $3/4$. The difference equals
$\delta=1/2$. Allowing equality in (9) would accept the sign character.
Given readings $x,y$ within $e_x,e_y$ of $P_B(a),P_B(a_1)$
respectively, $|y|+e_y+e_x<|x|+\delta$ implies (9) by the triangle
inequality. The arithmetic hypothesis matters. Adding 1 to $a_1(B+1)$
leaves (9) unchanged and produces a sequence outside the class model.

**From ideal weights.** The input can instead be a multiplicative
weight $w$ on all nonzero integral ideals, with $w(I)=1$ on principal
ideals and $a(n)=\sum_{NI=n} w(I)$ for $n>0$. If $[I]=[J]$, choose
an integral ideal $A$ in the inverse class. Then $IA$ and $JA$ are
principal, so $w(I)w(A)=w(J)w(A)=1$. Cancellation makes $w$ constant
on each class. It descends to a character, which supplies the modulus
one property as well. Conversely every class character gives such
weights. Thus (9) forces $w(I)=1$ for every ideal, even if several
ideals have the same norm. When $h=1$ the normalization alone forces
all weights to be one. `selected_weights_h2` omits the numerical
test in this case.

### What must be supplied for a selected label

A `Row H` contains an actual label $L$ of $H$, a standard function
$V$ holomorphic away from one possible pole on $\Re s=1$, its ordinary
series on $\Re s>1$ and the `WX01.OmitsFactors` comparison of
$H(L)$ with $V$ in the strip. Only $V$ is evaluated at 2.

* `Supply H` asks for one row per represented field whose positive
  coefficients come from some $\chi$ and pass (9). The standard then
  agrees with the given continuation throughout the strip by the
  singleton case of `WX01.product_test_iff`. Every omitted factor is
  nonzero there, so the same label works at every original mark.
* `Packets H` accepts a finite list of such class models with
  $\sum_C\sum_i\chi_i(C)\ne0$ in place of a named passing row. The
  total equals $h$ times the number of trivial rows, including repeats.
* `Lists H` fixes a finite list of rows per field. For arbitrarily
  large $N$ require some row passing (9) and some character with

$$
\sum_{n=1}^N \left|\frac{a(n)-a_\chi(n)}{n^2}\right|
\le \frac{1}{N+1}.
\tag{10}
$$

Both choices in (10) may change with $N$. A single passing row recurs
at unbounded lengths. Once $N\ge B$ and the error is below that row's
strict slack in (9), the fitted character must be trivial. Each fixed
positive coefficient then differs from $a_1(n)$ by at most
$n^2/(N+1)$ along unbounded lengths, hence equals it. Only (9) is a
single finite test. The approximate model in (10) requires unbounded
lengths.

These three conditions are equivalent to `StripMatches H`. For every
represented continuation one label agrees on the whole strip up to
the allowed omissions. Conversely a strip match gives a singleton
row using the continuation itself as standard. This route demands
more of the witness than the pointwise zero cover, which permits a
different label at each zero.

| Lean source in `WX02.ClassTest` | Main declarations |
|---|---|
| [URHWXDedekindClassGap.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassGap.lean) | `weighted_gap` and `traceTotal_ne_zero_iff` |
| [URHWXDedekindMinkowski.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindMinkowski.lean) | `representative`, `partial_gap` and `finite_iff` |
| [URHWXDedekindClassSeries.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassSeries.lean) | `expansion`, `sample_iff` and `full_gap` |
| [URHWXDedekindClassCoefficients.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassCoefficients.lean) | `member_iff_weights`, `weights_iff`, `pass_of_errors`, `checked_iff`, `pass_iff_two` and `singleton_test` |
| [URHWXDedekindClassModel.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassModel.lean) | `Row.member_iff`, `supply_iff`, `Supply.witness` and `packets_iff` |
| [URHWXDedekindClassApprox.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassApprox.lean) | `trivial_of_error`, `approx_iff`, `lists_iff` and `cutoff_alone` |
| [URHWXDedekindClassCheck.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassCheck.lean) | `selected_class_h2`, `selected_weights_h2`, `selected_packet_h2`, `selected_list_h2` and `shared_products` |

**Remaining supplier.** `selected_class_providers` and
`selected_class_root` take `Supply selectedFamilies.hecke` for
the second cover. The other six root arguments are unchanged. With
the actual WX-01 lifts `S`, `Shared S` requires (9) and (10) for
one of their already fixed standards per represented field. This
gives `S.Products` with one factor. `selected_shared_of_classes`
still takes the WX-03 outside levels, Grand reflection and image,
and motivic order cases. The abstract selected data supply neither
the class models nor the estimates. WX-02 and WX-I02 remain open.

## 11. Moving labels and the completion polynomial at one half

For a represented field $K$, consider standards from the ordinary
ideal-class sector of §10. There are two ways to find a trivial row
without computing $B$ or $h$.

* With independent rows, look for a coefficient mean or a scaled
  right-hand value that stays away from zero along a subsequence.
  The label can change at every reading.
* With the fixed WX-01 lifts, inspect the polynomial of the actual
  lift. If its associated Grand object has no mark at 1, the standard
  is trivial exactly when the polynomial vanishes at $1/2$.

Both statements require an arithmetic model of the standard. Neither
supplies the missing selected labels.

### The common limit

Fix one row with coefficients $a$ and standard $V$. The hypothesis
`Approx K a` in (10) is equivalent to `Member K a` even before
testing (9). The group of class characters is finite. One fitted
character recurs at unbounded lengths. For fixed $n>0$ its coefficient
error is bounded by $n^2 e_N$ along these lengths, so it vanishes.
This works for any nonnegative $e_N\to0$. Exact membership gives
zero error at every length.

For the recovered character $\chi$ put

$$
M_N(a)=\frac{1}{N}\sum_{n=1}^N a(n),\qquad R_x(V)=(x-1)V(x),\quad x>1.
$$

Let $A_C(N)$ count nonzero integral ideals in class $C$ of norm at
most $N$. Grouping by norm and then by class gives
$N M_N(a)=\sum_C A_C(N)\chi(C)$. The
[ideal counting theorem](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/NumberField/Ideal/Asymptotics.lean)
gives the same limit $c_K$ for $A_C(N)/N$ in every class.
The [Abel limit for Dirichlet series](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/LSeries/SumCoeff.lean)
applies by absolute convergence on the right. Thus

$$
\lim_{N\to\infty} M_N(a)=\lim_{x\downarrow1} R_x(V)
=c_K\sum_C\chi(C)
=\begin{cases}
\operatorname{Res}_{s=1}\zeta_K(s) & \chi=1,\\
0 & \chi\ne1 .
\end{cases}
\tag{11}
$$

Here the residue denotes the positive right limit in the
[class number formula](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/NumberField/DedekindZeta.lean).
For the trivial character the standard agrees with the ideal-counting
series on the right. No value at the singular point is used.

### Changing the list at every reading

For each represented $K$ choose $\varepsilon>0$. At arbitrarily large
$N$ let a finite list of rows $r_i$ over $K$ and complex weights
$w_i$ satisfy

$$
\sum_i |w_i|\le1,\qquad
\left|\sum_i w_i M_N(a_i)\right|\ge\varepsilon.
\tag{12}
$$

This is `Means H`. The alternative `Residues H` uses $R_x(V_i)$
at real $x$ arbitrarily close to 1 from above. Single rows with
weight one are allowed. Each contributing row must have its **own**
arbitrarily accurate fits (10). The number of rows, the actual
labels and the weights may vary without a fixed finite pool.

The triangle inequality gives an entry of modulus at least
$\varepsilon/2$ at each success. Some character recurs along these
successes. All rows with this character have identical readings at
the same argument. Equation (11) forces the recurring character to
be trivial. Take any actual row that supplied it. Conversely a
trivial row works by itself for every sufficiently late reading.
Thus each test is equivalent to `Supply H` and gives one label
working at every mark of the represented continuation.

**Why one fit per label fails.** At length $N$ change only coefficient
$N+1$ of the ideal counts by adding one. This gives a perfect fit
through $N$ and the correct mean at $N$. For $N\ge B$ it passes (9)
but has no class model by `checked_iff`. This is a counterexample
at the coefficient level. It makes no claim that such sequences
occur among selected labels.

### A single polynomial evaluation on the shared lifts

Use the [WX-01 lifts](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeShared.lean) `S` over the
fixed Grand adapter `G`. For a label $L$ write $g=S.\mathrm{datum}(L)$,
$W=(G.\mathrm{data}(g)).F$ and $p$ for its clearing polynomial.
The [gamma data](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHGamma.lean) also give a scale $a$ and
shifts $\mu_k$ with nonnegative real parts. Write

$$
B(s)=p(s-1/2),\qquad
T(s)=W(s-1/2)e^{-a(s-1/2)}
\prod_k\Gamma_{\mathbb R}(s+\mu_k)^{-1}.
$$

Here $B(s)$ denotes the shifted polynomial. The reciprocal gamma
factors are entire. The [WX-01 comparison](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHecke.lean)
identifies the series on a right half-plane. The identity theorem
then gives $T=BV$ off the one possible exceptional point of $V$ on
$\Re s=1$. In particular the identity holds in the strip and on
the right.

If $g$ has no Grand mark at 1, the adapter's `no_extra_zeros`
forces $W(1/2)\ne0$ because the center of 1 is $1/2$. Every removed
factor is nonzero there, so $T(1)\ne0$. Let $c$ denote (11).
Taking right limits gives

$$
B(1)c=0,\qquad B(1)=0\ \Longrightarrow\ T(1)=B'(1)c.
\tag{13}
$$

The second identity uses $B(x)/(x-1)$ as a difference quotient.
Consequently $p(1/2)=0$ exactly when $\chi=1$, and that root must
be simple. The nonvanishing hypothesis matters. An extra polynomial
factor could otherwise vanish in both $T$ and $B$.

There is an equivalent test on the raw selected function $f$.
The finite omission formula gives $f=V U$ in the strip with $U$
continuous and $U(1)\ne0$. From $TU=Bf$ along real $x\uparrow1$,
$f(x)$ has a finite limit exactly when $B(1)\ne0$. Hence failure
of a finite left limit detects the same trivial row. This uses
only strip values of $f$. The right limit in (11) uses $V$.

| Lean source in `WX02.ClassTest` | Main declarations |
|---|---|
| [URHWXDedekindClassFits.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassFits.lean) | `finite_characters`, `fits_iff_member` and `approx_iff_member` |
| [URHWXDedekindClassMean.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassMean.lean) | `countIn_tendsto`, `mean_tendsto`, `scaled_tendsto` and `mainTerm_ne_zero_iff` |
| [URHWXDedekindClassMoving.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassMoving.lean) | `combined_iff`, `detected_iff`, `means_iff` and `residues_iff` |
| [URHWXDedekindClassBoundary.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassBoundary.lean) | `Boundary.first_order`, `Boundary.finiteLeft_iff` and `Row.pass_iff_zero` |
| [URHWXDedekindClassGamma.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassGamma.lean) | `cleared_identity`, `liftBoundary` and `derivative_formula` |
| [URHWXDedekindClassPoint.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassPoint.lean) | `point_iff`, `point_simple`, `polynomial_iff_shared` and `left_iff_shared` |
| [URHWXDedekindClassEndpoints.lean](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassEndpoints.lean) | `one_fit_fails`, `selected_mean_h2`, `selected_residue_h2`, `selected_point_h2` and `selected_left_h2` |

**Selected inputs.** `selected_mean_root` changes only the second
cover input. For the fixed lifts, `PolynomialRows S` requires one
actual label per represented field with class fits and a polynomial
root at $1/2$. `LeftRows S` uses the left limit test instead.
`selected_point_root` obtains `NoOne` from the Grand readout and
sparse budget via [`sparse_iff_no_right`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXRight.lean).
`selected_shared_of_points` obtains it directly from
[`GrandImage.no_right`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXI06Grand.lean) before constructing
the covers. The separate WX-03, reflection and motivic inputs remain
explicit. The selected rows and their arithmetic models remain open.
