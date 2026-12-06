# From the uniform zeta family to an actual certificate gate

Status: independently reviewed paper bridge. The two prerequisite notes
were published together at
`6c04d6da026786a44d85c1093f82a0bd7103287b` and both exact contents were
read back before this bridge file was constructed:

- [Uniform moment family](UNIFORM_ZETA_MOMENT_FAMILY.md).
- [Uniform rational seeds](UNIFORM_ZETA_RATIONAL_SEEDS.md).

No new native theorem, compiler result, final certification, or database
admission is asserted. The marker `!=!` for this bridge is scoped to
paper construction and exact source publication/readback only.

## 1. What the 7-to-9 link supplies

For integer 2 <= r < s and J >= 0, the first input constructs
\[
D_J=E_J^{(r)}E_{J+1}^{(s)}-E_{J+1}^{(r)}E_J^{(s)}>0,
\qquad D_{J+1}<D_J/4.
\]
It is a rational linear form in zeta(r), zeta(s), and 1. Define
\[
d_{r,J}=L_{J+1}^{(r)}-L_J^{(r)},\qquad
C_J=d_{r,J}d_{s,J+1}-d_{r,J+1}d_{s,J}.
\]
The increment has the positive representation
\[
d_{r,J}=\frac1{2\Gamma(r)a_r}
  \int_0^\infty u^{r-1}e^{-u}y(u)^J\,du,
\]
because (1-y(u))/(1+exp(-u))=1/2. Strict covariance of the
increasing functions u^(s-r) and y(u), under this positive measure,
therefore gives C_J>0. More precisely, the positive pair integral
for D_J acquires the factor (1-y(u))(1-y(v)) for C_J. Hence
\[
\boxed{D_J/4<C_J<D_J.} \tag{1}
\]
In particular C_J is a positive rational number.

## 2. Adjacent elimination recovers the original endpoint exactly

The same-index identity is
\[
D_J=d_{r,J}E_J^{(s)}-d_{s,J}E_J^{(r)}.
\]
Use E_(J+1)^(r)=E_J^(r)-d_(r,J), and the corresponding identity
at weight s. Expanding the following combination gives
\[
\boxed{d_{r,J+1}D_J-d_{r,J}D_{J+1}
       =C_J E_{J+1}^{(r)}.} \tag{2}
\]
For clarity, write A=d_(r,J), A1=d_(r,J+1), B=d_(s,J),
B1=d_(s,J+1), E=E_J^(r), and F=E_J^(s). The left side becomes
\[
A_1(AF-BE)-A[A_1(F-B)-B_1(E-A)]
=(AB_1-A_1B)(E-A),
\]
which proves (2) exactly.

At r=7 and s=9, this eliminates zeta(9), but dividing by C_J
leaves precisely zeta(7)-L_(J+1)^(7). The apparent stronger bound
\[
0<C_JE_{J+1}^{(7)}<2\,8^{-J}
\]
contains the shrinking rational multiplier C_J. Primitive integer
normalization removes it. If L_(J+1)^(7)=p/q in lowest terms, the
primitive integer polynomial associated with C_J*(X-L_(J+1)^(7))
is exactly qX-p, up to sign. There is no new rational endpoint or
primitive denominator improvement from this adjacent elimination.

This calculation applies to every integer pair 2<=r<s. It identifies
precisely what the uniform mixed-weight positivity does and what this
particular elimination does not add.

## 3. A different construction changes the rational endpoint

The second input instead uses a finite geometric correction at one
weight. For even M>=2 define
\[
\alpha_M^{(r)}=A_{2M,M}^{(r)}
=\sum_{j=0}^{M}(-2)^j\binom MjL_{2M+j}^{(r)}\in\mathbb Q.
\]
It supplies an actual new rational lower seed and an exact rational
width U_M^(r), with
\[
\boxed{0<\zeta(r)-\alpha_M^{(r)}<U_M^{(r)}\le2/27^M.} \tag{3}
\]
The bound is uniform for all integer r>=2. At r=7 the seed lies
strictly between 1 and 97/96. No value of zeta(9) is an input.
The alternating coefficients are part of the exact rational formula;
floating point cancellation is not a valid certificate evaluation.

Reduce alpha_M^(7)=p_M/q_M with q_M>0. The associated degree-one
integer polynomial is P_M(X)=q_M X-p_M. Equation (3) gives
\[
0<P_M(\zeta(7))<q_M U_M^{(7)}\le2q_M/27^M. \tag{4}
\]
For every positive integer denominator budget D, either of the tests
\[
Dq_M U_M^{(7)}\le1,\qquad\text{or the sufficient test}\qquad
2Dq_M\le27^M \tag{5}
\]
therefore excludes rational denominators at most D. This is the
existing integer-lattice reasoning applied to this newly identified
actual seed; it does not identify this seed with a different moment
determinant, pole space, or previously used arithmetic cost sequence.

The exact finite integer implementation from the second input uses
\[
H=63\,2^{2M}\operatorname{lcm}(1,\ldots,3M+1)^7,
\quad n=H\alpha_M^{(7)},\quad W=HU_M^{(7)},
\quad g=\gcd(|n|,H).
\]
Here n and W are integers, W>0, and q_M=H/g. The first test in (5)
is exactly D*W<=g. This is a concrete primitive-content target with
all of its finite data specified.

## 4. Conditional closure and the remaining supply

The following paper implication is complete:
\[
\left[\forall D\in\mathbb Z_{>0}\ \exists M\ge2\text{ even}:\quad
 2D\operatorname{den}(A_{2M,M}^{(7)})\le27^M\right]
\Longrightarrow\zeta(7)\notin\mathbb Q. \tag{6}
\]
For a hypothetical rational zeta(7)=b/d, take D=d and apply (5).
One may replace the displayed sufficient inequality by the exact
acceptance predicate D*W<=g. A finite accepted packet supplies only its
finite denominator exclusion. For example, the second input proves
the bounded D=17 packet using A_(0,2)^(7)=127/126. That example uses
J=0 and is outside the balanced family J=2M.

No cofinal supply in (6) has been constructed. In particular:

- The uniform analytic error bound does not estimate q_M or g.
- The mixed-weight contraction does not supply that arithmetic bound.
- The standing AHVR hypothesis is not used in (1)-(6). Any AHVR route
  must prove a specialization controlling the actual content g, an
  equivalent reduced-denominator inequality, or a separately identified
  witness. A prime-count estimate alone is not such an identification.
- The finite index-ten carry witness remains its own earlier result;
  it does not establish (6) for this different seed family.

## 5. Formal and project evidence boundary

The two paper edges and this bridge have explicit statements and proofs.
Uniform Lean adapters for the integral, finite geometric correction,
rational identity, and certificate receiver have not been built in this
batch. The twenty-four retained Zeta7Spine requests are unchanged and
retain execution/result UNKNOWN in this thread.

No local Lean/Lake/kernel audit, numerical execution, explicit hashing,
CI runtime observation, new compiler request, provider-pin adoption,
or project-goal change is part of this paper batch. The broader MMSM
goal and its open native analytic providers remain unchanged.
