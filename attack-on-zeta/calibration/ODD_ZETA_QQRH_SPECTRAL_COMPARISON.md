# Exact QQRH spectral comparison and one finite scalar closure test

The uniform arithmetic input in this development is the fixed
[CONJECTURE_ZETA_ODD](../CONJECTURE_ZETA_ODD.md) anchor. The single scalar
closure criterion below retains that input together with canonical
all-slope QQRH.

## Scope and evidence

This B-Tier development strengthens
[ODD_ZETA_QQRH_ATTACHMENT.md](ODD_ZETA_QQRH_ATTACHMENT.md), whose published
source baseline is
randogelist/attack-on-stokes@851a9a5264005b431043239723190961739663a4.
It retains the actual Euler--Hankel roots and the actual QQRH zero
predicate. Its new comparison requires no arithmetic-admission premise.

The central result is
\[
\boxed{
\forall\beta\ \mathrm{QQRH}_\Lambda(m_\beta)
\iff b_\Lambda\le a_s
\iff \mathcal D_s\otimes I-I\otimes\mathcal B_\Lambda\succeq0.
}
\]
Here \(a_s\) is the infimum of our arithmetic defects, while \(b_\Lambda\)
is the supremum of the actual zeros' normalized horizontal defects.
The two spectra are constructed separately and compared, not identified.

The actual finite Riesz transport then compresses all arithmetic-slope
tests into a single sequence of finite expressions. Combined with the
previous all-odd scalar sequence, this gives one nonnegative finite scalar
whose convergence to zero is equivalent to uniform arithmetic admission
together with canonical all-slope QQRH.

**PREPARED_SOURCE:** the new
[UniformAdjacentQQRHObstruction.lean](../OddZetaConditional/UniformAdjacentQQRHObstruction.lean)
and extended
[Zeta7QQRHAttachment.lean](../OddZetaConditional/Zeta7QQRHAttachment.lean)
contain statically reviewed proof bodies for the finite cone and actual
zero-defect equivalences. No Lean execution or native certification is
claimed. Supremum/infimum operators, heat and resolvent formulas, finite
Riesz mixtures, and the entire product below are on-paper results.
No research axiom or omitted proof is added by the Lean modules.
No project goal or provider pin is changed.

## 1. Two independently defined defects

Fix an odd exponent \(s\ge3\), and a finite block \(\beta=(J,n)\),
\(J\ge0,n\ge1\). Retain
\[
\rho_0=p_0/q_0,\quad \rho_1=p_1/q_1,\quad
\Delta_\beta=p_1q_0-p_0q_1>0,
\]
\[
\gamma_\beta=q_1(\rho_1-\rho_0)=\Delta_\beta/q_0,\quad
\sigma_\beta=\frac1{1+\gamma_\beta},\quad
d_\beta=1-\sigma_\beta=\frac{\gamma_\beta}{1+\gamma_\beta},
\quad m_\beta=\gamma_\beta^{-1/2}.
\]
All arithmetic costs and defects use the actual reduced rational roots.
Write
\[
a_s=\inf_\beta d_\beta\in[0,1).
\]
The retained admission conjecture is
\[
U_s:\ \forall B\in\mathbb N_{\ge1}\ \exists\beta:\ B\gamma_\beta<1,
\qquad U_s\iff a_s=0.
\]

For an actual designated zero \(\rho\) of the canonical datum \(\Lambda\),
write
\[
x_\rho=\Re\rho-\frac12,\qquad y_\rho=\Im\rho.
\]
Define its angular defect by
\[
b_\rho=
\begin{cases}
\displaystyle\frac{x_\rho^2}{x_\rho^2+y_\rho^2},
 &(x_\rho,y_\rho)\ne(0,0),\\[5pt]
0,&(x_\rho,y_\rho)=(0,0).
\end{cases}
\]
The central value is zero. Add a dummy zero index \(*\) with \(b_*=0\),
and set
\[
\boxed{b_\Lambda=\sup_{\rho\in\mathcal Z_\Lambda\cup\{*\}}b_\rho\in[0,1].}
\]
The dummy index makes every construction nonempty without changing a
nonempty zero supremum. Multiplicity may be retained by repeated indices;
it does not alter this supremum.

For the Riemann datum the actual zero set is the zeros of riemannZeta in
the open critical strip, precisely as in the native QQRH predicate.
For a completed-family datum, keep its actual designated-zero
identification. On that realization,
\[
b_\Lambda=0\iff\text{every designated zero is on the critical line}.
\]

For a noncentral zero, the squared-zero angular coordinate also satisfies
\[
b_\rho=\frac12\left(1+
\frac{\Re((\rho-\tfrac12)^2)}{|(\rho-\tfrac12)^2|}\right).
\]
This formula needs the noncentral qualification: assigning zero to the
angular quotient at the center would give \(1/2\), rather than \(b_\rho=0\).

## 2. Exact native QQRH comparison without assuming admission

Native QQRH excludes the open wedge
\[
|y_\rho|<m|x_\rho|.
\]
For \(m>0\), its complement at every zero is equivalent to
\[
b_\rho\le\frac1{1+m^2}.
\]
The central case satisfies both statements automatically. Taking the
supremum gives
\[
\boxed{\mathrm{QQRH}_\Lambda(m)\iff b_\Lambda\le\frac1{1+m^2}.}
\]
The weak inequality is essential: native QQRH permits zeros on the wedge
boundary. No supremum attainment is required.

At our arithmetic slope,
\[
\frac1{1+m_\beta^2}=d_\beta,
\]
and hence
\[
\boxed{\mathrm{QQRH}_\Lambda(m_\beta)\iff b_\Lambda\le d_\beta.}
\]
Taking all blocks proves the strengthened exact endpoint
\[
\boxed{
\forall\beta\ \mathrm{QQRH}_\Lambda(m_\beta)
\iff b_\Lambda\le a_s.
}
\tag{1}
\]
Neither side assumes \(U_s\) or canonical RH.

### Integer quadratic cones

At each actual zero the same condition has the division-free forms
\[
\boxed{
\gamma_\beta y_\rho^2-x_\rho^2\ge0
\iff
\Delta_\beta y_\rho^2-q_0x_\rho^2\ge0.
}
\tag{2}
\]
Thus each actual rational section defines an integer quadratic cone, and
native QQRH at its slope is exactly the assertion that all designated
zeros lie in that closed cone. The integer coefficient is the previous
reduced denominator \(q_0\), because \(q_0\gamma_\beta=\Delta_\beta\).

The signed global margin is
\[
\boxed{\mathcal M_{\Lambda,s}=a_s-b_\Lambda.}
\]
If \(b_\Lambda-a_s=\varepsilon>0\), choose a block with
\(d_\beta<a_s+\varepsilon/3\), and a zero with
\(b_\rho>b_\Lambda-\varepsilon/3\). Then
\[
b_\rho-d_\beta>\varepsilon/3.
\]
The failure therefore has a strict pairwise witness even when neither
extremum is attained.

A joint budget-\(B\) certificate and sampled QQRH assertion imply
\[
b_\Lambda\le d_\beta<\frac1{B+1}.
\]
Conversely, an off-critical zero with \(x_\rho\ne0\) limits every jointly
certified budget:
\[
\boxed{B<\frac{y_\rho^2}{x_\rho^2}=\frac{1-b_\rho}{b_\rho}.}
\]
This is a numerical obstruction to cofinal joint certification.

## 3. QQRH becomes positivity of our existing rational Gram matrices

Retain the rational positive-definite matrix from the earlier attachment:
\[
Q_\beta=q_1(\rho_1uu^\top-L)\succ0,\qquad
g_\beta=u^\top Q_\beta^{-1}u=\gamma_\beta^{-1}.
\]
For one actual zero, abbreviate \(x=x_\rho,y=y_\rho\). Then
\[
\boxed{
\begin{aligned}
|y|\ge m_\beta|x|
&\iff y^2-g_\beta x^2\ge0\\
&\iff y^2Q_\beta-x^2uu^\top\succeq0\\
&\iff
\begin{pmatrix}
Q_\beta&xu\\
xu^\top&y^2
\end{pmatrix}\succeq0.
\end{aligned}
}
\tag{3}
\]
For the rank-one comparison, use
\[
(u^\top v)^2\le g_\beta\,v^\top Q_\beta v.
\]
The block-matrix equivalence is the Schur-complement criterion, since
\(Q_\beta\) is positive definite. Its determinant is exactly
\[
\det Q_\beta\,(y^2-g_\beta x^2).
\]

The previously constructed rational minimizing direction
\[
c_\beta=\frac{Q_\beta^{-1}u}{g_\beta}\in\mathbb Q^n
\]
satisfies \(u^\top c_\beta=1\) and
\(c_\beta^\top Q_\beta c_\beta=\gamma_\beta\). Consequently
\[
\boxed{
c_\beta^\top(y^2Q_\beta-x^2uu^\top)c_\beta
=\gamma_\beta y^2-x^2.
}
\tag{4}
\]
Every failure of sampled native QQRH has a negative value in this same
known rational direction. The actual zero coordinates remain analytic
inputs; the direction does not depend on them.

For a noncentral zero, whitening and dividing by \(x^2+y^2\) gives
\[
(1-b_\rho)I-b_\rho ww^\top,\qquad
w=Q_\beta^{-1/2}u,\quad\|w\|^2=g_\beta.
\]
Its eigenvalue along \(w\) is
\[
\boxed{1-b_\rho(1+g_\beta)=\frac{d_\beta-b_\rho}{d_\beta},}
\]
and all orthogonal eigenvalues are \(1-b_\rho\). Thus a strict sampled
wedge violation introduces exactly one negative direction. At the
central zero the original comparison matrix is zero; the divided
formula is not used.

## 4. A quantitative comparison operator and an actual-zero resolvent

On the arithmetic index space and augmented zero index space, define
\[
\mathcal D_s=\operatorname{diag}(d_\beta),\qquad
\mathcal B_\Lambda=\operatorname{diag}(b_\rho).
\]
The canonical angular operator is bounded and positive:
\[
0\le\mathcal B_\Lambda\le I,\qquad
\|\mathcal B_\Lambda\|=b_\Lambda.
\]
Now define the bounded self-adjoint comparison operator
\[
\boxed{\mathcal C_{\Lambda,s}
=\mathcal D_s\otimes I-I\otimes\mathcal B_\Lambda.}
\]
Its diagonal entries are \(d_\beta-b_\rho\), so
\[
\boxed{
\inf\operatorname{spec}\mathcal C_{\Lambda,s}=a_s-b_\Lambda,
\qquad
\|(\mathcal C_{\Lambda,s})_-\|=(b_\Lambda-a_s)_+.
}
\tag{5}
\]
In particular, (1) becomes an exact positivity criterion:
\[
\forall\beta\ \mathrm{QQRH}_\Lambda(m_\beta)
\iff\mathcal C_{\Lambda,s}\succeq0.
\]

There is a bounded contraction formulation, valid even when \(a_s=0\):
\[
\mathcal T_{\Lambda,s}
=(I+\mathcal D_s)^{-1/2}\otimes(I+\mathcal B_\Lambda)^{1/2}.
\]
Its exact norm is
\[
\boxed{
\|\mathcal T_{\Lambda,s}\|^2=\frac{1+b_\Lambda}{1+a_s}.
}
\tag{6}
\]
Thus sampled QQRH is equivalent to \(\mathcal T_{\Lambda,s}\) being a
contraction. Under \(U_s\), its squared norm is exactly \(1+b_\Lambda\).
No inverse of the possibly gapless \(\mathcal D_s\) is taken.

### Relative RR--Herglotz criterion

Choose strictly positive probability weights \(w_\beta,v_\rho\) retaining
every arithmetic label and every augmented zero index. A countable
enumeration with dummy padding allows dyadic weights throughout. Define
\[
F_{\Lambda,s}^{\rm rel}(z)
=\sum_{\beta,\rho}
\frac{w_\beta v_\rho}{d_\beta-b_\rho-z}.
\]
The series is normally convergent in the upper half-plane. Its positive
spectral weights make \(F^{\rm rel}\) automatically Herglotz. In the
complex-residue convention, each term has residue \(-w_\beta v_\rho\).

The informative condition is
\[
\boxed{
zF_{\Lambda,s}^{\rm rel}(z)\text{ is Herglotz}
\iff\mathcal C_{\Lambda,s}\succeq0
\iff\forall\beta\ \mathrm{QQRH}_\Lambda(m_\beta).
}
\tag{7}
\]
Indeed, with \(\lambda_{\beta,\rho}=d_\beta-b_\rho\),
\[
zF^{\rm rel}(z)
=-1+\sum_{\beta,\rho}w_\beta v_\rho
\frac{\lambda_{\beta,\rho}}{\lambda_{\beta,\rho}-z}.
\]
If every \(\lambda_{\beta,\rho}\ge0\), its imaginary part is nonnegative.
If a negative atom \(\lambda_0=-h<0\) of weight \(w_0>0\) is present,
evaluate at \(z=-h+iy\). Its contribution is \(-w_0h/y\); all other
negative atoms help, while positive atoms contribute at most \(y/h^2\)
in total because \(0<\lambda_{\beta,\rho}<1\). Small \(y>0\) makes
the imaginary part negative.

This resolvent contains actual canonical zero coordinates and actual
arithmetic defects, through a specified product construction. It needs
no assertion that their two original resolvents are identical.

An equivalent two-resolvent description uses
\[
F_s(z)=\sum_\beta\frac{w_\beta}{d_\beta-z},\qquad
F_\Lambda(z)=\sum_\rho\frac{v_\rho}{b_\rho-z}.
\]
For \(t\ge0\),
\[
zF_s(t+z)\text{ Herglotz}\iff t\le a_s,
\]
\[
-zF_\Lambda(t+z)\text{ Herglotz}\iff b_\Lambda\le t.
\]
Their simultaneous shift set is exactly \([b_\Lambda,a_s]\), interpreted
as empty when \(b_\Lambda>a_s\). The opposite signs reflect a lower
spectral edge on the arithmetic side and an upper edge on the zero side.

## 5. One scalar heat response measures the exact matching margin

With the same weights, let
\[
\boxed{
\mathcal H_{\Lambda,s}(t)
=\sum_{\beta,\rho}w_\beta v_\rho
e^{-t(d_\beta-b_\rho)},\qquad t\ge0.
}
\]
It is finite and factors:
\[
\mathcal H_{\Lambda,s}(t)
=\left(\sum_\beta w_\beta e^{-td_\beta}\right)
\left(\sum_\rho v_\rho e^{tb_\rho}\right).
\]
The exact exponential rate is
\[
\boxed{
\lim_{t\to\infty}\frac{\log\mathcal H_{\Lambda,s}(t)}t
=b_\Lambda-a_s.
}
\tag{8}
\]
The upper bound follows from every difference being at least
\(a_s-b_\Lambda\). For the lower bound, choose one pair whose difference
is within any prescribed positive error of that infimum. Its positive
weight contributes only a constant to the logarithm.

Therefore
\[
\boxed{
\mathcal H_{\Lambda,s}\text{ bounded on }[0,\infty)
\iff\mathcal H_{\Lambda,s}(t)\le1\ \forall t\ge0
\iff b_\Lambda\le a_s.
}
\]
If \(a_s<b_\Lambda\), the response grows exponentially. If \(a_s\ge
b_\Lambda\), every exponent is nonpositive.

Under \(U_s\), the rate in (8) is exactly \(b_\Lambda\). The two cases are
\[
\begin{array}{c|c}
b_\Lambda=0&
\mathcal H_{\Lambda,s}(t)\to0,\quad
t^{-1}\log\mathcal H_{\Lambda,s}(t)\to0\\
b_\Lambda>0&
\mathcal H_{\Lambda,s}(t)\to\infty,\quad
t^{-1}\log\mathcal H_{\Lambda,s}(t)\to b_\Lambda.
\end{array}
\]
For the first line, the canonical factor is one and dominated convergence
uses \(d_\beta>0\) at every finite block. Thus under admission, boundedness,
decay to zero, contraction, and the relative Herglotz condition all become
equivalent to canonical all-slope QQRH.

## 6. Exact native Bernstein growth interpretation

Retain the actual analytic completion and its regular anchor hypotheses
from
[UNIVERSAL_RIESZ_BERNSTEIN_CAYLEY_EQUIVALENCE.md](../../langlands-assembly/UNIVERSAL_RIESZ_BERNSTEIN_CAYLEY_EQUIVALENCE.md).
For a positive regular anchor \(h\), use the exact analytic row variation,
with capped root rate
\[
\Gamma_B(\Lambda,h)
=\max\left(1,\limsup_N V_{\Lambda,N}(h)^{1/N}\right).
\]
The source's exact zero formula implies
\[
1-\Gamma_B(\Lambda,h)^{-2}
=\sup_\rho
\frac{4h^2x_\rho^2}{(h^2+|\rho-\tfrac12|^2)^2}.
\]
At a noncentral zero of radius \(r_\rho\), the expression is
\[
b_\rho\,\frac{4h^2r_\rho^2}{(h^2+r_\rho^2)^2}.
\]
Its radial factor has supremum one at \(h=r_\rho\). Removing irregular
anchors does not change the supremum, since they are discrete and the
normalized expression is continuous. Hence
\[
\boxed{
b_\Lambda
=\sup_{h>0\ {\rm regular}}
\left(1-\Gamma_B(\Lambda,h)^{-2}\right).
}
\tag{9}
\]
The cap handles an empty zero divisor. Real off-line zeros give
\(b_\Lambda=1\) by approaching their excluded optimal anchor.

For a finite arithmetic block, the exact score comparison is
\[
\boxed{
\mathrm{QQRH}_\Lambda(m_\beta)
\iff
\forall h>0\ {\rm regular},\
\sigma_\beta\,\Gamma_B(\Lambda,h)^2\le1.
}
\tag{10}
\]
Equivalently,
\[
q_0\bigl(\Gamma_B(\Lambda,h)^2-1\bigr)\le\Delta_\beta
\quad\text{for every regular anchor}.
\]
Thus the canonical Bernstein growth and our rational GGH score enter an
exact multiplicative inequality.

The all-anchor formula concerns analytic row variations. It does not
permit evaluating a prime expansion outside its absolute-convergence
region. A single fixed anchor detects the zero/nonzero RH obstruction
but radially attenuates its angular size; there is no general uniform
lower comparison with \(b_\Lambda\) without a radial bound.

## 7. A single sequence of finite Riesz expressions

The actual source
[UNIVERSAL_FINITE_RIESZ_QQRH_SLOPE_TRANSPORT.md](../../langlands-assembly/UNIVERSAL_FINITE_RIESZ_QQRH_SLOPE_TRANSPORT.md)
avoids the small-anchor issue. It uses one actual admissible arithmetic
anchor, finite third-order Riesz data, and
\[
Q_{\Lambda,\theta,k},\qquad
X_k=\lceil e^{4k}\rceil,\qquad 0\le\theta\le1.
\]
Its diagonal cutoff error is uniformly bounded by
\[
|Q_{\Lambda,\theta,k}-[z^k]H_\theta(z)|
\le6C_\Lambda(16e^{-4})^k.
\]
The exact logarithmic-derivative response \(H_\theta\) has genuine poles
precisely at the mapped zeros in the corresponding open wedge.

Enumerate the arithmetic sections once as \(\beta_1,\beta_2,\ldots\),
and put
\[
\theta_j=\frac2\pi\arctan m_{\beta_j}
=\frac2\pi\arccos\sqrt{d_{\beta_j}},
\]
\[
\theta_*=\sup_j\theta_j
=\frac2\pi\arccos\sqrt{a_s}\in(0,1].
\]
The finite mixture at stage \(k\ge1\) is
\[
\boxed{
W_{\Lambda,s,k}
=\sum_{j=1}^{k}2^{-j}|Q_{\Lambda,\theta_j,k}|^2.
}
\tag{11}
\]
It uses only \(k\) arithmetic sections and the actual finite Riesz
coefficients of order \(k\), all at the same cutoff \(X_k\). It is a
finite nonnegative real expression; it is not asserted to be rational.

Let \(r_\Lambda(\theta)\in(0,1]\) be the capped closest genuine pole
radius of \(H_\theta\), as in the source, and set
\[
G_\Lambda(\theta)=1/r_\Lambda(\theta).
\]
For \(\theta=1\) this is the full canonical Cayley growth rate
\(\Gamma_C(\Lambda)\). Then
\[
\boxed{
\max\left(1,\limsup_{k\to\infty}
W_{\Lambda,s,k}^{1/(2k)}\right)
=G_\Lambda(\theta_*).
}
\tag{12}
\]
In particular, without assuming \(U_s\),
\[
\boxed{
\limsup_k W_{\Lambda,s,k}^{1/(2k)}\le1
\iff \forall\beta\ \mathrm{QQRH}_\Lambda(m_\beta)
\iff b_\Lambda\le a_s.
}
\tag{13}
\]

### Proof of the finite-mixture rate

Write \(T(z)=(1+z)/(1-z)\) and
\[
\omega_r(z)=\frac{T(z)^r-1}{T(z)^r+1},\qquad 0\le r\le1.
\]
The actual logarithmic-derivative chain rule gives
\[
H_{\theta_j}(z)
=\omega_{\theta_j/\theta_*}'(z)\,
H_{\theta_*}(\omega_{\theta_j/\theta_*}(z)).
\]
Each \(\omega_r\) is a disk self-map fixing zero, so
\(|\omega_r(z)|\le|z|\). Its derivatives are uniformly bounded on any
fixed smaller disk. For every \(R<r_\Lambda(\theta_*)\), Cauchy estimates
therefore give a bound
\[
|[z^k]H_{\theta_j}|\le C_R R^{-k}
\]
uniformly in \(j\). The same bound, with the geometric cutoff error,
controls (11), whose total weight is less than one. This proves the
upper bound in (12).

For the lower bound, each fixed \(j\) is included for all \(k\ge j\), so
\[
W_{\Lambda,s,k}^{1/(2k)}
\ge2^{-j/(2k)}|Q_{\Lambda,\theta_j,k}|^{1/k}.
\]
If \(G_\Lambda(\theta_*)>1\), a closest genuine pole is attained in the
open disk. Its zero lies strictly inside the \(\theta_*\)-wedge and is
therefore inside all sufficiently close sampled wedges. The corresponding
mapped pole varies continuously as \(\theta_j\to\theta_*\), so the
supremum of the capped fixed-sample growth rates is
\(G_\Lambda(\theta_*)\). If the supremum is attained by a sample, that
sample suffices directly. When \(G_\Lambda(\theta_*)=1\), the cap gives
the remaining lower bound. This proves (12).

Finally the union of the sampled open wedges is precisely the open
\(\theta_*\)-wedge. Boundary zeros remain allowed. The source's genuine
pole correspondence proves (13).

Under \(U_s\), \(\theta_*=1\), so (12) sharpens to
\[
\boxed{
\max\left(1,\limsup_k W_{\Lambda,s,k}^{1/(2k)}\right)
=\Gamma_C(\Lambda).
}
\]
Thus a single sequence of finite arithmetic/Riesz expressions reproduces
the full canonical root rate once the arithmetic slopes are cofinal.
No exchange of an arbitrary pointwise limit and supremum is used.

## 8. Uniform odd admission plus QQRH in one finite scalar limit

Retain the earlier monotone rational sequence from
[ODD_ZETA_EQUIVALENCE_CHAIN.md](ODD_ZETA_EQUIVALENCE_CHAIN.md):
\[
M_{\ell,N}
=\max_{J+n\le N}\sigma_{2\ell+1,J,n},\qquad
A_N=\sum_{\ell=1}^{N}2^{-\ell}M_{\ell,N},\qquad
D_N=1-A_N.
\]
Here \(J\ge0,n\ge1,N\ge1\). Equivalently, writing
\[
a_s(N)=\min_{J+n\le N}d_{s,J,n},
\]
we have
\[
D_N=2^{-N}+\sum_{\ell=1}^{N}2^{-\ell}a_{2\ell+1}(N).
\]
Dominated convergence gives the exact limit
\[
\boxed{
D_N\downarrow D_\infty
=\sum_{\ell\ge1}2^{-\ell}a_{2\ell+1}.
}
\]
All summands are nonnegative, so \(D_\infty=0\) exactly when admission
holds at every odd weight.

Choose one benchmark weight, for example \(s_*=7\), and define
\[
\boxed{
\mathscr C_{\Lambda,N}
=D_N+\frac{\log(1+W_{\Lambda,7,N})}{2N}\ge0.
}
\tag{14}
\]
Every term is a finite expression in the actual rational roots and
actual finite Riesz data. The logarithm makes the capped root-growth
criterion into a nonnegative defect. By (12),
\[
\boxed{
\limsup_N\mathscr C_{\Lambda,N}
=D_\infty+\log G_\Lambda(\theta_{*,7}).
}
\tag{15}
\]
Both terms on the right are nonnegative.

Consequently, on the actual analytic realization,
\[
\boxed{
\mathscr C_{\Lambda,N}\longrightarrow0
\iff
\left(\forall s\text{ odd}\ge3,\ U_s\right)
\land
\left(\forall m>0,\mathrm{QQRH}_\Lambda(m)\right).
}
\tag{16}
\]
For the forward implication, (15) forces every arithmetic gap to zero,
so \(\theta_{*,7}=1\), and the remaining growth term is the full canonical
\(\log\Gamma_C(\Lambda)\). For the reverse implication, both terms in
(14) tend to zero. A nonnegative sequence has limit zero exactly when
its limsup is zero, so no additional monotonicity of \(\mathscr C\) is
needed or asserted.

With the actual RH identification, (16) is uniform admission together
with \(\mathrm{RH}_\Lambda\). The existing irrationality receiver then
gives irrationality of every odd zeta value. This does not claim that
irrationality conversely supplies admission.

For one selected canonical datum, this is its RH statement. A universal
or automorphic-family RH assertion requires the corresponding quantifier
over actual data and their analytic providers.

Suggested on-paper endpoint:

**UNIFORM_ODD_ZETA_QQRH_SINGLE_SCALAR_CLOSURE.**

This names a derived conditional receiver, not an asserted proof that
the scalar converges to zero and not a change of the active project goal.

### Positive lower bounds from either kind of obstruction

The scalar retains a finite obstruction to rationality. If
\(\zeta(2\ell+1)=p/q\), the previous denominator estimate gives
\[
\boxed{\mathscr C_{\Lambda,N}\ge D_N
\ge\frac{2^{-\ell}}{q+1}\qquad\text{for every }N\ge1.}
\]
This bound uses no QQRH assumption.

An actual off-critical zero also forces a positive asymptotic obstruction,
even without admission. For such a zero \(\rho\), let
\[
\theta_\rho=\frac2\pi\arccos\sqrt{b_\rho/2}.
\]
It lies strictly inside this wedge. At the fixed admissible anchor
\(h_\Lambda\), orient \(\xi_\rho=\pm(\rho-\tfrac12)\) to have positive
real part and set
\[
p_\rho=
\frac{(\xi_\rho/h_\Lambda)^{1/\theta_\rho}-1}
     {(\xi_\rho/h_\Lambda)^{1/\theta_\rho}+1}.
\]
This is a genuine mapped pole with \(0<|p_\rho|<1\). Regularity of the
anchor excludes zero. Define
\[
\boxed{\varepsilon_\rho
=\min\left\{\frac{b_\rho}{16},
            \log\frac1{|p_\rho|}\right\}>0.}
\]
Then
\[
\boxed{\limsup_N\mathscr C_{\Lambda,N}\ge\varepsilon_\rho.}
\]
If \(a_7\ge b_\rho/2\), the arithmetic contribution alone gives
\(D_\infty\ge a_7/8\ge b_\rho/16\). Otherwise
\(\theta_{*,7}>\theta_\rho\), and subordination gives
\(G_\Lambda(\theta_{*,7})\ge G_\Lambda(\theta_\rho)\ge|p_\rho|^{-1}\).
Equation (15) proves the alternative lower bound.

Thus a canonical zero cannot be hidden from the joint scalar by keeping
the arithmetic slopes bounded: either the arithmetic term stays positive,
or the Riesz growth term detects that zero. The zero obstruction is a
limsup statement; it is not an asserted eventual pointwise lower bound
on every finite term.

## 9. A sparse entire-function realization repairs the earlier auxiliary obstruction

The original all-section resolvent has atomic boundary singularities
accumulating at zero under \(U_s\), and its finite-mass weights cannot be
globally converted into positive integer multiplicities. A sparse
reciprocal selection gives a genuine alternative construction.

Under \(U_s\), choose rational certificates recursively so that
\[
\gamma_{\beta_k}<4^{-k},
\qquad
\gamma_{\beta_{k+1}}<\gamma_{\beta_k}/4.
\]
The second requirement makes the selected defects distinct. Each search
uses exact rational inequalities; termination follows from admission.
Set
\[
d_k=\frac{\gamma_{\beta_k}}{1+\gamma_{\beta_k}},
\qquad \lambda_k=1/d_k>4^k.
\]
Then \(\sum_k1/\lambda_k=\sum_kd_k<\infty\), and
\[
\boxed{
E_s(z)=\prod_{k\ge1}(1-d_kz)
=\prod_{k\ge1}\left(1-\frac z{\lambda_k}\right)
}
\]
converges locally uniformly to a nonzero real entire function with
\(E_s(0)=1\). Its zeros are simple, positive, and escape to infinity.
The geometric bound implies
\[
\log\max_{|z|\le R}|E_s(z)|
\le\sum_k\log(1+R4^{-k})
=O((\log R)^2),
\]
so it is a genus-zero product of order zero.

The exact logarithmic derivative is
\[
\boxed{-\frac{E_s'(z)}{E_s(z)}
=\sum_k\frac1{\lambda_k-z},}
\]
which is Herglotz on the upper half-plane. The zeros have positive integer
multiplicities; the displayed negative logarithmic derivative has
negative integer residues, in the conventional residue sign.
The original arithmetic cost is recovered without loss:
\[
\boxed{\gamma_{\beta_k}=\frac1{\lambda_k-1}.}
\]

There is explicit product-tail control. For \(R>0\), if
\(R4^{-(K+1)}\le1/2\), the analytic logarithm of the tail on \(|z|\le R\)
obeys
\[
\left|\log\prod_{k>K}(1-d_kz)\right|
\le2R\sum_{k>K}d_k
<\frac{2R}{3}\,4^{-K}.
\]

This repairs the two auxiliary entire-realization issues by changing the
coordinate and selecting a sparse cofinal family. It is not a canonical
completed L-function: no prescribed Euler product, completion factor,
functional equation, or identification with actual zeta zeros is
supplied. The selection still depends on the open admission provider.
Conversely, a selection from the actual defects with
\(\lambda_k>4^k\) forces \(U_s\), since
\(\gamma_{\beta_k}<1/(4^k-1)\to0\).

## 10. What has been strengthened, and what remains open

The new mathematical bridge is the exact comparison \(b_\Lambda\le a_s\),
its integer cone and Gram forms, and its operator, Herglotz, heat, and
finite-Riesz equivalents. It is stronger than merely matching cutoff
formulas or sampling cofinally after assuming admission.

The single finite scalar (14) packages the complete joint condition
without silently dropping either input. It can be used as a receiver
for a future asymptotic estimate, and its finite construction is fixed.

The direction of the remaining arithmetic problem is now explicit.
Under canonical RH, \(b_\Lambda=0\), so \(b_\Lambda\le a_s\) holds for
every positive arithmetic spectrum. That comparison cannot force
\(a_s=0\). Deriving uniform admission from QQRH still needs an independent
upper estimate on the actual arithmetic defects, such as the prescribed
finite Riesz comparison in the preceding attachment.

Likewise, admission supplies \(a_s=0\) but not positivity of the comparison
operator. Proving that positivity would imply canonical RH through the
exact bridge above. Neither vanishing assertion is established here.

The native source records and any historical endpoint axioms retain
their original evidence status. The new Lean modules prove their
conditional finite identities from ordinary arguments for Mathlib's
Riemann zeta datum; they do not invoke an inhabited QQRH endpoint package.
The \(\Lambda\)-family versions use the on-paper designated-zero and
analytic realization. All infinite and analytic extensions in this note
remain B-Tier derivations.
