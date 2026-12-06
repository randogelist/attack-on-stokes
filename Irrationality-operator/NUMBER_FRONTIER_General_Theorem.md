# General witnessed frontier theorem

**Project:** Number-Theory / Irrationality-operator  
**Branch:** main  
**Date:** 6 December 2026  
**Version:** 1.0  
**Status:** B-Tier theorem with a complete on-paper proof. The new generalization has not been compiled by a native Lean worker.  
**Working label:** GENERAL_WITNESSED_FRONTIER

The user-selected theorem NUMBER_FRONTIER_1 retains its name. It is an exact specialization of the theorem below.

## 1. The generalized theorem

Choose integers \(q_0\ge1\) and \(p_0\in\mathbb Z\). Let

\[
q_{n+1}=r_nq_n,\qquad r_n\in\mathbb N.
\]

Independently choose nondecreasing integer weights \(w_j\), \(j\ge1\), satisfying

\[
w_j\ge4,\qquad w_j\longrightarrow\infty,\qquad
r_{j-1}\ge2w_j.
\tag{A}
\]

Define the finite digit alphabets

\[
M_j=\left\lfloor\frac{r_{j-1}}{w_j}\right\rfloor\ge2.
\]

For any allowed digit sequence, set

\[
X(c)=\frac{p_0}{q_0}+\sum_{j=1}^{\infty}\frac{c_j}{q_j},
\qquad 1\le c_j\le M_j.
\]

Let

\[
H=\{X(c):1\le c_j\le M_j\},\qquad
T=\{X(c):c_j\in\{1,2\}\},
\]

and let \(\alpha\) be the all-one member.

### Arithmetic and topology

Under (A) alone, the series converges uniformly over all digit choices. With

\[
p_{n+1}=r_np_n+c_{n+1},
\]

every output has the exact integer prefix and witness

\[
\boxed{
\frac{p_n}{q_n}
=\frac{p_0}{q_0}+\sum_{j=1}^{n}\frac{c_j}{q_j},
\qquad
\frac1{r_n}<q_nX(c)-p_n
\le\frac2{w_{n+1}}\longrightarrow0.
}
\tag{1}
\]

Consequently,

\[
\boxed{
\begin{gathered}
\alpha\in T\subset H\subset\mathbb R\setminus\mathbb Q,\\
|T|=|H|=2^{\aleph_0},\\
T,H\text{ are compact and perfect},\\
\operatorname{Leb}(H)=0,\qquad \dim_HT=0.
\end{gathered}
}
\tag{2}
\]

The coding map is injective. For a denominator bound \(D\ge1\), any index with

\[
\boxed{w_{n+1}>2D}
\tag{3}
\]

excludes every rational value with denominator at most \(D\), for every member of the family.

### Exact dimension

Put \(N_n=\prod_{j=1}^{n}M_j\). Under (A) alone, the dimension is

\[
\boxed{
\dim_HH
=\liminf_{n\to\infty}
\frac{\log N_n}{\log(q_{n+1}/M_{n+1})}
=\liminf_{n\to\infty}
\frac{\log q_n-\sum_{j=1}^{n}\log w_j}
{\log q_n+\log w_{n+1}}.
}
\tag{4}
\]

In particular, full dimension has an exact criterion:

\[
\boxed{
\dim_HH=1
\quad\Longleftrightarrow\quad
\sum_{j=1}^{n+1}\log w_j=o(\log q_n).
}
\tag{E}
\]

An equivalent form convenient for the earlier cubic proof is

\[
\boxed{
\sum_{j=1}^{n}\log(2w_j)
=o(\log q_{n-1}).
}
\tag{E'}
\]

There is no upper growth restriction on the ratios \(r_n\).

### Transcendental subfamily

Set

\[
U=\limsup_{n\to\infty}\frac{\log q_{n+1}}{\log q_n}.
\]

Every binary member satisfies \(\mu(X)\ge U\), where \(\mu\) is the irrationality exponent. Thus

\[
\boxed{U>2\quad\Longrightarrow\quad
T\text{ consists entirely of transcendental numbers}.}
\tag{5}
\]

This last inference uses Roth's established theorem. If \(U=\infty\), every binary member is Liouville by the constructed approximations themselves.

Combining (A), (E), and \(U>2\) gives the full generalized frontier:

\[
\boxed{
\begin{gathered}
\alpha\in T\subset H\subset\mathbb R\setminus\mathbb Q,\\
|T|=|H|=2^{\aleph_0},\\
\dim_HT=0,\qquad\dim_HH=1,\qquad\operatorname{Leb}(H)=0,\\
T\text{ consists entirely of transcendental numbers},\\
0<q_nX-p_n\le2/w_{n+1}\quad(X\in H).
\end{gathered}
}
\tag{6}
\]

All hypotheses concern the chosen integers, weights, and their growth. Irrationality of the generated values is a conclusion. No AHVR identification or AHVRPNT hypothesis enters this theorem.

The theorem also yields an exact dimension interpolation inside the original family:

\[
\boxed{
\alpha_b\in T_b=H_{b,0}\subsetneq H_{b,s}\subsetneq H_{b,1}=H_b,
\quad \dim_HH_{b,s}=s\quad(0<s<1).
}
\]

Section 6.1 constructs these sets, preserves the original uniform witnesses, and proves that the whole \(H_{b,s}\) is transcendental and non-Liouville for \(s<1/4\).

## 2. Convergence, exact prefixes, and irrationality

From the digit bound and divisibility,

\[
\frac{c_j}{q_j}
\le\frac{r_{j-1}}{w_jq_j}
=\frac1{w_jq_{j-1}}.
\]

Condition (A) implies \(r_n\ge8\), and in particular \(r_n\ge2\). The displayed majorant is therefore summable, uniformly over all digits.

The recurrence for \(p_n\) gives

\[
\frac{p_{n+1}}{q_{n+1}}
=\frac{p_n}{q_n}+\frac{c_{n+1}}{q_{n+1}},
\]

which proves the prefix identity by induction.

The residual is a positive tail. Since \(w_j\) is nondecreasing,

\[
\begin{aligned}
q_nX-p_n
&=\sum_{j>n}\frac{q_nc_j}{q_j}\\
&\le\frac1{w_{n+1}}
\sum_{\ell=0}^{\infty}2^{-\ell}\\
&=\frac2{w_{n+1}}.
\end{aligned}
\]

The first omitted digit contributes at least \(1/r_n\), and later terms are strictly positive. This proves (1).

If \(X=A/d\) with \(1\le d\le D\), an index satisfying (3) would give

\[
0<q_nA-dp_n
=d(q_nX-p_n)
\le\frac{2D}{w_{n+1}}<1.
\]

The middle quantity is an integer, a contradiction. This proves irrationality uniformly over the entire family.

For computable integer input sequences and digits, the output is computable with the explicit approximation bound

\[
0<X-\frac{p_n}{q_n}
\le\frac2{w_{n+1}q_n}
\le\frac1{2q_n}
\le2^{-n-1}.
\tag{7}
\]

If the weights are computable, searching for an index satisfying (3) terminates. Arbitrary infinite parameter sequences remain valid mathematical inputs; the theorem does not require all parameters to be computable.

## 3. Unique coding and perfect sets

Suppose two codes first differ at index \(k\). Then

\[
\begin{aligned}
|X(c)-X(d)|
&\ge\frac1{q_k}
-\sum_{j>k}\frac{|c_j-d_j|}{q_j}\\
&\ge\frac1{q_k}
-\sum_{j>k}\frac{M_j}{q_j}\\
&\ge\frac1{q_k}\left(1-\frac2{w_{k+1}}\right)\\
&\ge\frac1{2q_k}>0.
\end{aligned}
\tag{8}
\]

The sign also agrees with the sign of the first differing digit. If codes agree through index \(n\), their outputs differ by at most \(2/(w_{n+1}q_n)\), which tends to zero.

Thus decoding is continuous and injective. The product of the finite alphabets is compact and perfect, with continuum cardinality, because every alphabet has at least two elements. A continuous injection from this compact space into \(\mathbb R\) is a homeomorphism onto its image. This proves the topology and cardinality in (2). The same proof applies to binary digits.

## 4. Lebesgue measure and Hausdorff dimension

### 4.1 Nullity from the digit restrictions

There are \(N_n=\prod_{j=1}^{n}M_j\) prefixes at depth \(n\). Each cylinder is contained in an interval beginning at \(p_n/q_n\), with length at most

\[
\frac2{w_{n+1}q_n}.
\]

Since

\[
N_n\le
\prod_{j=1}^{n}\frac{r_{j-1}}{w_j}
=\frac{q_n}{q_0\prod_{j=1}^{n}w_j},
\]

the total covering length is at most

\[
\boxed{
\frac2{q_0\prod_{j=1}^{n+1}w_j}\longrightarrow0.
}
\]

Therefore \(\operatorname{Leb}(H)=0\).

### 4.2 Exact dimension, including all intermediate scales

Give each digit independently the uniform distribution on its allowed alphabet, and let \(\nu\) be the induced probability measure on \(H\).

The exact diameter of each level-\(n\) cylinder is

\[
d_n=\sum_{j>n}\frac{M_j-1}{q_j}.
\]

Both extreme continuations occur, so this is its actual diameter. It decreases strictly to zero. Set \(t_n=M_{n+1}/q_{n+1}\). The digit and tail bounds imply

\[
\frac{t_n}{2}\le d_n\le4t_n,
\qquad d_n\le\frac1{2q_n}.
\tag{9a}
\]

Indeed, \(M_{n+1}-1\ge M_{n+1}/2\) gives the lower bound. The upper bound follows from
\(d_n\le2/(w_{n+1}q_n)\) and
\(M_{n+1}\ge r_n/(2w_{n+1})\).

A level-\(n\) cylinder has mass \(1/N_n\). Its hull begins at
\(p_n/q_n+\sum_{j>n}1/q_j\), so the hull starts lie on a translated \(q_n^{-1}\) grid. Distinct finite prefixes give distinct starts.

An interval \(I\) of length \(\ell\) therefore intersects at most \(\ell q_n+2\) such cylinders. Hence

\[
\nu(I)\le\frac{\ell q_n+2}{N_n}.
\tag{9}
\]

Let

\[
\delta_*=\liminf_n\frac{\log N_n}{-\log d_n}.
\]

The bounds \(N_n\le q_n/q_0\) and \(d_n\le1/(2q_n)\) show \(0\le\delta_*\le1\). Covering \(H\) by its \(N_n\) cylinder hulls proves \(\dim_HH\le\delta_*\): for any \(s>\delta_*\), a subsequence has \(N_nd_n^s\to0\).

For the reverse inequality, fix \(0<s<\delta_*\). Eventually \(1/N_n\le d_n^s\). Given a sufficiently small interval length \(\ell\), choose \(n\) with

\[
d_{n+1}\le\ell<d_n.
\]

If \(\ell q_{n+1}<1\), the next-level grid bound gives

\[
\nu(I)\le\frac3{N_{n+1}}
\le3d_{n+1}^s\le3\ell^s.
\]

If \(\ell q_{n+1}\ge1\), use \(N_{n+1}=N_nM_{n+1}\) and (9a):

\[
\begin{aligned}
\nu(I)
&\le\frac{3\ell q_{n+1}}{N_{n+1}}
=\frac{3\ell}{N_nt_n}\\
&\le12\ell d_n^{s-1}
\le12\ell^s.
\end{aligned}
\]

Thus every sufficiently small interval has mass at most \(12\ell^s\). Summing over covers gives a positive lower bound for the \(s\)-dimensional Hausdorff measure, and hence \(\dim_HH\ge s\). Let \(s\uparrow\delta_*\).

This proves
\(\dim_HH=\delta_*\).
The comparison \(t_n/2\le d_n\le4t_n\) gives the first expression in (4).

For the explicit weight expression, note first that \(r_n\to\infty\), so \(\log q_n/n\to\infty\). The floor bounds give

\[
\log N_n
=\log(q_n/q_0)-\sum_{j=1}^{n}\log w_j+O(n),
\]

while

\[
\log(q_{n+1}/M_{n+1})
=\log q_n+\log w_{n+1}+O(1).
\]

The errors are negligible relative to the denominator, proving the second expression in (4).

Writing \(W_n=\sum_{j=1}^{n}\log w_j\), the complementary ratio is
\((W_n+\log w_{n+1})/(\log q_n+\log w_{n+1})\).
It tends to zero exactly when \(W_{n+1}=o(\log q_n)\), which proves (E). Index shifting and \(n=o(\log q_{n-1})\) give the equivalent form (E').

### 4.3 The binary dimension is always zero

Already under (A),

\[
r_n\ge2w_{n+1}\longrightarrow\infty,
\]

so averaging \(\log r_j\) gives \(\log q_n/n\to\infty\).

The difference between two binary continuations after a common prefix is at most

\[
\sum_{j>n}\frac1{q_j}\le\frac2{q_{n+1}}.
\]

There are \(2^n\) binary prefixes. For every \(s>0\),

\[
2^n\left(\frac2{q_{n+1}}\right)^s\longrightarrow0.
\]

This proves \(\dim_HT=0\).

### 4.4 Why full dimension has an additional condition

Set \(w_j=j+3\) and \(r_{j-1}=2w_j\). Then every alphabet has exactly two digits, so \(H=T\) and \(\dim_HH=0\).

All the arithmetic, compactness, perfection, nullity, and cardinality conclusions still hold. Thus (A) alone does not force full dimension; the prefix-count condition supplies genuine additional information.

## 5. Transcendence and approximation exponents

The general residual bound also controls approximation of every member of \(H\). Define

\[
V=\limsup_n\frac{\log w_{n+1}}{\log q_n}.
\]

Then

\[
\boxed{\mu(X)\ge1+V\qquad(X\in H).}
\tag{10a}
\]

For any exponent below \(1+V\), the bound
\(0<X-p_n/q_n\le2/(w_{n+1}q_n)\)
supplies infinitely many approximations with that exponent. The reduced-denominator justification is the same one given below for binary digits.
Thus \(V>1\) makes the entire family \(H\) transcendental by Roth; \(V=\infty\) makes the entire family Liouville.

The binary subfamily admits the stronger bound from its uniformly bounded digits.

For \(X\in T\), all digits lie between one and two. Because every ratio is at least eight,

\[
\frac1{q_{n+1}}
<
e_n:=X-\frac{p_n}{q_n}
\le\frac{2}{q_{n+1}}\sum_{\ell\ge0}8^{-\ell}
<\frac3{q_{n+1}}.
\tag{10}
\]

Let \(\sigma<U\), and choose \(\rho\) with \(\sigma<\rho<U\). Infinitely many indices satisfy \(q_{n+1}>q_n^\rho\), so at those indices, eventually,

\[
0<e_n<3q_n^{-\rho}<q_n^{-\sigma}.
\]

Reducing \(p_n/q_n\) only decreases its denominator, preserving this approximation inequality with the reduced denominator. The prefixes are distinct, strictly increasing, bounded, and converge to an irrational number; their reduced denominators therefore tend to infinity. Thus \(\mu(X)\ge U\).

Roth's theorem says that an algebraic irrational has only finitely many reduced rational approximations with any prescribed exponent strictly greater than two. If \(U>2\), the displayed approximations exclude algebraic irrationality, while Section 2 already excludes rationality. This proves (5). If \(U=\infty\), the same approximations satisfy the definition of a Liouville number.

### Optional finite upper exponent

If additionally

\[
1<L:=\liminf_n\frac{\log q_{n+1}}{\log q_n}
\le U<\infty,
\]

then

\[
\boxed{U\le\mu(X)\le\frac{UL}{L-1}\qquad(X\in T).}
\tag{11}
\]

To prove the upper bound, fix \(1<\ell<L\) and \(u>U\). Eventually
\(q_n^\ell\le q_{n+1}\le q_n^u\).
For a large rational denominator \(Q\), choose the first sufficiently late \(n\) with \(r_n\ge6Q\). Then \(r_{n-1}<6Q\), and

\[
q_{n-1}^{\ell-1}\le r_{n-1},\qquad
q_n<(6Q)^{\ell/(\ell-1)}.
\]

Equation (10) gives \(e_n\le1/(2Qq_n)\). If \(P/Q\ne p_n/q_n\), integer determinant separation yields

\[
|X-P/Q|\ge\frac1{2Qq_n}.
\]

If the two rationals coincide, then

\[
|X-P/Q|=e_n>\frac1{q_{n+1}}\ge q_n^{-u}.
\]

Both cases give a positive constant times \(Q^{-u\ell/(\ell-1)}\) as a lower bound. Letting \(\ell\uparrow L\) and \(u\downarrow U\) proves (11). The extra condition \(L>1\) belongs to this upper-bound argument.

## 6. Exact recovery of NUMBER_FRONTIER_1

For the original cubic construction, use the following inputs to the general theorem:

\[
\boxed{
q_n=b^{3^{n+1}}+1,\qquad
p_0=b^2-b+2,\qquad
w_j=(j+2)^2.
}
\tag{12}
\]

The integer ratio is

\[
r_n=
\frac{b^{3^{n+2}}+1}{b^{3^{n+1}}+1}
=a^2-a+1,\qquad a=b^{3^{n+1}}.
\]

The first two old fixed digits have been absorbed into the rational prefix:

\[
\frac{p_0}{q_0}
=\frac1{b+1}+\frac1{b^3+1}.
\]

The new digit \(c_j\) is exactly the old digit \(c_{j+1}\). Its allowed range is

\[
1\le c_j\le
\left\lfloor
\frac{b^{2\cdot3^j}-b^{3^j}+1}{(j+2)^2}
\right\rfloor,
\]

which is the original alphabet after this index shift.

For \(b\ge2\), the ratios satisfy \(r_{j-1}\ge2(j+2)^2\); for example, \(b^{3^j}\ge2(j+2)\) for \(j\ge1\), and \(a^2-a+1\ge a^2/2\). Thus (A) holds.

Furthermore,

\[
\sum_{j=1}^{n}\log(2w_j)=O(n\log n),
\qquad
\log q_{n-1}\sim3^n\log b,
\]

so (E') holds. Here \(L=U=3\). The all-one member, full digit family, and binary subfamily are therefore exactly \(\alpha_b,H_b,T_b\).

The original interval location follows from the prefix and the general tail estimate:

\[
\frac1{b+1}
<X
\le\frac1{b+1}+\frac{11}{9(b^3+1)}
<\frac1b.
\]

The last strict inequality is equivalent to \(9b^2-20b+9>0\), which holds for every integer \(b\ge2\).

Thus the generalized theorem yields the precise original statement

\[
\boxed{
\begin{gathered}
\alpha_b\in T_b\subset H_b
\subset\left(\frac1{b+1},\frac1b\right)\setminus\mathbb Q,\\
|T_b|=|H_b|=2^{\aleph_0},\\
\dim_HT_b=0,\qquad\dim_HH_b=1,\\
T_b\text{ consists entirely of transcendental numbers}.
\end{gathered}
}
\]

It also retains the more detailed conclusions: the two sets are compact and perfect, \(H_b\) is null, every member has the explicit integer witnesses, and binary members satisfy \(3\le\mu(X)\le9/2\).

### 6.1 A nested interpolation of the original frontier

Keep the original denominators and prefix from (12), and let \(s\in[0,1]\). Put

\[
a_s=\frac{2(1-s)}{1+2s}\in[0,2],
\]

\[
\boxed{
w_j(s)=
\min\left\{
\left\lfloor\frac{r_{j-1}}2\right\rfloor,\,
\max\left\{(j+2)^2,\,
\left\lceil q_{j-1}^{a_s}\right\rceil\right\}
\right\},
}
\tag{12a}
\]

\[
M_j(s)=\left\lfloor\frac{r_{j-1}}{w_j(s)}\right\rfloor,
\qquad
H_{b,s}=
\left\{\frac{p_0}{q_0}
+\sum_{j\ge1}\frac{c_j}{q_j}:
1\le c_j\le M_j(s)\right\}.
\]

The ratio has the exact form

\[
r_{j-1}=q_{j-1}^2-3q_{j-1}+3,
\]

which is odd and at least \(57\). The earlier alphabet inequality gives
\(\lfloor r_{j-1}/2\rfloor\ge(j+2)^2\).
Thus (12a) is nondecreasing in \(j\), is at least \((j+2)^2\), tends to infinity, and satisfies \(r_{j-1}\ge2w_j(s)\). All parameters are admitted from the first digit.

At \(s=1\), \(a_s=0\), so \(w_j(1)=(j+2)^2\): the digit alphabets are exactly those of \(H_b\).
At \(s=0\), \(a_s=2\), and clipping gives
\(w_j(0)=\lfloor r_{j-1}/2\rfloor\). Since \(r_{j-1}\ge57\), the corresponding digit bound is exactly two: \(H_{b,0}=T_b\).

As \(s\) increases, \(a_s\) and \(w_j(s)\) decrease, so \(M_j(s)\) increases. For distinct parameters, their digit counts are eventually strictly different. Unique coding therefore gives

\[
\boxed{
T_b=H_{b,0}\subsetneq H_{b,s}\subsetneq H_{b,t}
\subsetneq H_{b,1}=H_b
\quad(0<s<t<1).
}
\tag{12b}
\]

The analogous strict inclusions hold for any two distinct parameters in \([0,1]\). Every set contains the same all-one member \(\alpha_b\).

#### Exact dimensions and critical Hausdorff measure

For \(0<s<1\), the polynomial lower cutoff and the upper clipping in (12a) are eventually inactive. Thus \(w_j(s)=\lceil q_{j-1}^{a_s}\rceil\) eventually. The errors from the ceiling and the digit floor have summable logarithms.

The original denominators obey

\[
\sum_{j=1}^{n}\log q_{j-1}
=\frac12\log q_n+C_b+o(1).
\]

Writing \(N_n(s)=\prod_{j=1}^{n}M_j(s)\), it follows that

\[
\log N_n(s)
=\left(1-\frac{a_s}{2}\right)\log q_n+O(1),
\]

\[
\log(q_{n+1}/M_{n+1}(s))
=(1+a_s)\log q_n+o(1).
\]

The exact dimension formula gives

\[
\boxed{
\dim_HH_{b,s}
=\frac{1-a_s/2}{1+a_s}=s
\qquad(0\le s\le1).
}
\tag{12c}
\]

For \(0<s<1\), the exact cylinder diameters satisfy
\(d_n(s)\asymp q_n^{-(1+a_s)}\), so \(N_n(s)d_n(s)^s\) stays bounded above and below by positive constants. The two-scale mass proof in Section 4.2 applies at exponent \(s\) itself, while the cylinder covers give the upper measure bound. Hence

\[
\boxed{
0<\mathcal H^s(H_{b,s})<\infty
\qquad(0<s<1).
}
\tag{12d}
\]

This critical-measure conclusion is restricted to the interior parameters. At the endpoints, \(T_b\) is uncountable of dimension zero and \(H_b\) has Lebesgue measure zero.

#### One witness bound for all dimensions

Because \(w_j(s)\ge(j+2)^2\), all the sets share

\[
\boxed{
0<q_nX-p_n\le\frac2{(n+3)^2}
\qquad(X\in H_{b,s},\ 0\le s\le1).
}
\tag{12e}
\]

The single index \(n=D\) excludes every rational denominator at most \(D\), uniformly in \(b,s\), and the code. In the original unshifted indexing, the bound is the earlier \(2/(n+2)^2\); the initial fixed prefix retains its elementary bound.

#### Entire positive-dimensional transcendental subfamilies

For every member,

\[
\boxed{
\mu(X)\ge1+a_s=\frac3{1+2s}.
}
\tag{12f}
\]

For interior parameters this follows from \(w_{n+1}(s)\asymp q_n^{a_s}\) and (1). At \(s=0\), the clipped weights are asymptotic to \(q_n^2/2\), giving the same conclusion.

There is a finite upper bound for every \(s<1\):

\[
\boxed{
\frac3{1+2s}
\le\mu(X)
\le\frac{9(1+2s)}{2(1-s)}
\qquad(X\in H_{b,s},\ 0\le s<1).
}
\tag{12g}
\]

For \(0<s<1\), write \(a=a_s>0\). For a large rational denominator \(Q\), choose the first sufficiently late \(n\) with \(w_{n+1}(s)\ge4Q\). Then \(w_n(s)<4Q\), and eventually \(w_n(s)\ge q_{n-1}^a\). The original denominator identity gives \(q_n<q_{n-1}^3\), so

\[
q_n<(4Q)^{3/a}.
\]

The chosen prefix has error at most \(1/(2Qq_n)\). Determinant separation handles rational approximants different from that prefix. If the approximant equals the prefix, its error exceeds \(1/q_{n+1}>q_n^{-3}\). This yields an upper irrationality exponent \(9/a\), as displayed. At \(s=0\), equation (11) gives the endpoint \(9/2\).

Roth's theorem and (12g) imply

\[
\boxed{
0\le s<\frac14
\quad\Longrightarrow\quad
H_{b,s}\text{ consists entirely of transcendental non-Liouville numbers}.
}
\tag{12h}
\]

Thus the theorem extends the original zero-dimensional transcendental subset to explicit positive-dimensional transcendental subsets inside the very same \(H_b\).
For example,

\[
\boxed{
H_{b,1/10}\subset H_b,\qquad
\dim_HH_{b,1/10}=\frac1{10},\qquad
\frac52\le\mu(X)\le6
\quad(X\in H_{b,1/10}).
}
\]

Its \(1/10\)-dimensional Hausdorff measure is positive and finite. For \(s\ge1/4\), this argument retains irrationality of the entire family and transcendence of the common \(T_b\), without classifying every additional member as transcendental.

For rational \(s\), the ceilings in (12a) can be decided by integer power comparisons, so the integer data are computable. For arbitrary real \(s\), (12a) is a mathematical parameterization; the general effectivity statement in Section 2 applies whenever the chosen integer sequences are computable.

### 6.2 Perturbed cubic family

The previously established extension

\[
a_{k+1}=a_k^3+(a_k+1)h_k,\qquad h_k\in\mathbb N,
\]

is another specialization. Write \(Q_k=a_k+1\) and
\(f_k=a_k(a_k-1)+1+h_k\). Then take

\[
q_n=Q_{n+1},\qquad p_0=f_0+1,\qquad
r_n=f_{n+1},\qquad w_j=(j+2)^2.
\]

Again the prefix is \(1/Q_0+1/Q_1\), and all digit spaces agree after shifting the index. The earlier cubic lower growth verifies (A), (E'), and \(U\ge3\), independently of any upper growth of \(h_k\).

## 7. A specialization beyond the cubic family

For a concrete different denominator law, take

\[
\boxed{
q_n=16^{\lceil(5/2)^n\rceil},\qquad
p_0=0,\qquad
w_j=(j+2)^2.
}
\tag{13}
\]

Divisibility holds because the powers of 16 have increasing integer exponents. The exponent differences are at least \(n+2\): this is direct for \(n=0\), while for \(n\ge1\) one can use
\(\lceil x\rceil-\lceil y\rceil\ge\lfloor x-y\rfloor\) and
\((3/2)(5/2)^n\ge n+2\).
Consequently

\[
r_n\ge16^{n+2}\ge2(n+3)^2,
\]

which verifies (A).

The logarithmic weight sum is \(O(n\log n)\), whereas
\(\log q_{n-1}\asymp(5/2)^{n-1}\), so (E') holds. Also

\[
L=U=\frac52>2.
\]

This produces another compact, perfect, null, full-dimensional irrational family with a compact perfect binary transcendental subfamily of dimension zero. Its binary members satisfy

\[
\frac52\le\mu(X)\le\frac{25}{6}.
\]

Its denominator growth exponent is \(5/2\), whereas every nonnegative cubic-perturbation ladder has lower logarithmic exponent at least three. Thus (13) lies beyond that earlier recurrence class.

### 7.1 An exact power example

The nested construction in Section 6.1 already supplies every dimension inside the original family. A separate specialization illustrates how the general theorem also simplifies the integer data. Take

\[
q_n=16^{3^n},\qquad
p_0=0,\qquad
w_j=q_{j-1}^{3/2},\qquad
M_j=q_{j-1}^{1/2}.
\]

All weights and digit bounds are integers, and \(r_{j-1}=q_{j-1}^2\ge2w_j\).
Here

\[
N_n=(q_n/q_0)^{1/4},
\qquad d_n\asymp q_n^{-5/2}.
\]

The resulting family is compact and perfect, every member is transcendental with \(\mu(X)\ge5/2\), and

\[
\boxed{
\dim_HH=\frac1{10},
\qquad 0<\mathcal H^{1/10}(H)<\infty.
}
\]

The measure statement follows because \(N_nd_n^{1/10}\) is bounded above and below by positive constants, allowing the two-scale estimate in Section 4.2 at the critical exponent.

## 8. Rational transport with uniform witnesses

Let

\[
\phi(x)=\frac{Ax+B}{Cx+D},\qquad
A,B,C,D\in\mathbb Z,\qquad
\Delta=AD-BC\ne0.
\]

Choose an index \(k\) with

\[
w_{k+1}\ge4\max\{1,|C|\}.
\]

Then the entire family satisfies the explicit pole gap

\[
\boxed{|CX+D|\ge q_{k+1}^{-1}>0.}
\tag{14}
\]

For \(C=0\), this follows from the nonzero integer \(D\). For \(C\ne0\), write

\[
q_k(CX+D)=Cp_k+Dq_k+C(q_kX-p_k).
\]

The last term has absolute value at most \(1/2\). If the preceding integer is nonzero, this gives a lower bound \(1/(2q_k)\ge1/q_{k+1}\). If that integer is zero, the first omitted digit in (1) gives
\(|CX+D|>|C|/q_{k+1}\ge1/q_{k+1}\).

Set

\[
P_n=Ap_n+Bq_n,\qquad Q_n=Cp_n+Dq_n.
\]

Then

\[
\boxed{
Q_n\phi(X)-P_n
=\frac{\Delta(q_nX-p_n)}{CX+D},
}
\]

and hence

\[
\boxed{
0<|Q_n\phi(X)-P_n|
\le\frac{2|\Delta|q_{k+1}}{w_{n+1}}\longrightarrow0.
}
\tag{15}
\]

An index with \(w_{n+1}>2|\Delta|q_{k+1}D_0\) excludes all rational denominators at most \(D_0\) for the transformed family.

The map is bi-Lipschitz on \(H\), since \(H\) is bounded and (14) bounds its denominator away from zero:

\[
|\phi(x)-\phi(z)|
=\frac{|\Delta|\,|x-z|}
{|Cx+D|\,|Cz+D|}.
\]

Thus the topology, cardinalities, Hausdorff dimensions, nullity, and transcendence of the binary subfamily are preserved.

The union of all rational Möbius images of a fixed \(H\) satisfying (E) is a dense, null, meagre \(F_\sigma\) subset of the irrationals of dimension one. It is invariant under nonsingular rational Möbius transformations. Density follows already from rational translates of one member; the remaining claims follow from the countable union of the compact transformed families.

## 9. A common fixed HVR and BKQR realization

The arithmetic theorem has a realization in the same fixed operator used previously. The following definitions make that corollary self-contained.

For \(j\ge0\), let

\[
\lambda_j=2^{-3^{j+1}},\qquad
\gamma_j=\frac1{(j+1)(j+2)},\qquad
A_j=\frac{\gamma_j(1+\lambda_j)}{2(1-\lambda_j)},
\]

\[
B_*=1-\sum_jA_j.
\]

Since \(\gamma_j/2\le A_j\le9\gamma_j/14\) and \(\sum_j\gamma_j=1\), we have \(B_*\ge5/14\).

Define

\[
D_*=\operatorname{diag}(\lambda_0,\lambda_1,\ldots,1),
\qquad
u_*=(\sqrt{A_0},\sqrt{A_1},\ldots,\sqrt{B_*}),
\]

\[
D_U=D_*\oplus\operatorname{diag}(1/7,1/3).
\]

This is one fixed positive injective trace-class contraction, with \(\operatorname{Tr}D_U<2\). We have \(\|u_*\|=1\), and direct summation gives

\[
\langle u_*,(D_*+I)^{-1}u_*\rangle=\frac34.
\]

For any \(y\in[0,1]\), set

\[
v_y=\frac1{\sqrt2}
\left(u_*\oplus\sqrt y\oplus\sqrt{1-y}\right),
\qquad
R_y(r)=\langle v_y,(D_U+rI)^{-1}v_y\rangle.
\]

Then \(\|v_y\|=1\), and

\[
\boxed{R_y(1)=\frac34+\frac y{16}.}
\tag{16}
\]

### 9.1 Exact admission of every generalized family

For \(X\in H\), use

\[
y=q_0X-p_0.
\]

The initial witness bound gives \(0<y\le2/w_1\le1/2\), so the encoding is valid. Let \(k_n=q_n/q_0\in\mathbb N\). Then

\[
\boxed{
16k_nR_y(1)
-\left[p_n+(12-p_0)k_n\right]
=q_nX-p_n.
}
\tag{17}
\]

Thus the positive residual of the integer linear form is preserved exactly, with no loss in its error envelope. In particular every admitted resolvent readout is irrational, and the readout images of \(T\) are transcendental under \(U>2\).

When the original scalar family already lies in \([0,1]\), direct encoding with \(y=X\) instead recovers the earlier affine readout \(R_X(1)=3/4+X/16\). The normalization above accommodates arbitrary rational prefixes and placements.

### 9.2 Uniform maximal logarithmic growth

For small \(r>0\), let \(j(r)\) be the least index with \(\lambda_{j(r)}\le r\). The low-spectrum mass of \(v_y\) is at least

\[
\frac12\sum_{j\ge j(r)}A_j
\ge\frac1{4(j(r)+1)}.
\]

Therefore, uniformly in \(y\),

\[
\frac1{8r(j(r)+1)}
\le R_y(r)\le\frac1r.
\]

Since \(j(r)=O(\log\log(1/r))\),

\[
\boxed{
\lim_{r\downarrow0}
\frac{\log R_y(r)}{\log(1/r)}=1.
}
\tag{18}
\]

All eigenvalues are positive, so dominated convergence also gives \(rR_y(r)\to0\). The growth does not require a zero eigenvector.

### 9.3 The BKQR identities

Define

\[
T_r=(rI-D_U)(rI+D_U)^{-1},
\qquad
Q_r=I-T_r^2=4rD_U(D_U+rI)^{-2}.
\]

The scalar inequality \(0\le4r\lambda/(r+\lambda)^2\le1\) gives \(0\le Q_r\le I\). Differentiating the resolvent for \(r>0\) gives

\[
\boxed{
\langle v_y,Q_rv_y\rangle
=4r\,\frac d{dr}[rR_y(r)].
}
\tag{19}
\]

The corresponding positive moment hierarchy is

\[
\boxed{
\langle v_y,Q_r^{\,a+1}(I-Q_r)^k v_y\rangle\ge0
\qquad(a,k\in\mathbb N).
}
\tag{20}
\]

These are concrete B-Tier operator identities for the generalized family. The arithmetic admission is (1) and (17); (18)–(20) give its common HVR/BKQR structure.

## 10. Native development interfaces

The already prepared FrontierPrefix.lean candidate uses arbitrary positive \(q\) and an integer recurrence \(q_{n+1}=f_nq_n\). Its exact-prefix interfaces include FrontierPrefix_clearing, FrontierPrefix_fraction_eq, and FrontierPrefix_integer_clearing. The present generalization matches that existing level of abstraction.

The new proof can be developed with independent edges first:

| Edge | Mathematical content |
|---|---|
| Integer prefix | Divisibility and numerator recurrence give the exact rational partial sums. |
| Digit tail | The independent weights give the uniform positive residual bound. |
| Coding geometry | Prefix separation and product alphabets give topology and cardinality. |
| Prefix counts | The two-scale mass bound gives the exact dimension formula and its full-dimension criterion. |
| Binary approximation | Next-denominator tails give dimension zero and the approximation exponent. |
| Fixed operator | The calibrated diagonal operator gives the affine readout and BKQR identities. |

Bridges then assemble integer irrationality, full frontier geometry, transcendence using Roth, rational transport, and the fixed-operator realization. The cubic factorization and index shift in Section 6 give the specialization bridge back to NUMBER_FRONTIER_1.

This document adds no native compiler result. The generic prefix files were previously prepared as source candidates; they and the new mathematical modules retain their respective evidence states.

## Sources and earlier project results

1. NUMBER_FRONTIER_1_Witness_Preserving_Extension.md: the perturbed cubic family, exact rational transport, and earlier full-dimension argument.
2. NUMBER_FRONTIER_1_Adaptive_Completeness.md: the fixed operator \(D_U\), its calibrated readout, uniform growth, and the adaptive range theorem.
3. Cubic_Frontier_Theorem_B_Tier.md: the original NUMBER_FRONTIER_1 statement and its cubic specialization.
4. K. F. Roth, “Rational approximations to algebraic numbers,” Mathematika 2 (1955), 1–20. [Original paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EFB89E2873019B246F004FAA06E05A7F/S0025579300000644a.pdf/rational-approximations-to-algebraic-numbers.pdf). Used only for the finite-exponent transcendence conclusion.
5. [Prepared generic prefix source](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/Intermediate/FrontierPrefix.lean).
6. [Existing BKQR contractive defect-square source](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/c6b95fd9e3d792270026da083bddddbc72bacb22/Derivations/BKQR/DefectGramSquare.lean). The source preserves its supplied contractive-realization hypotheses; this document constructs a specific positive contraction on paper.
