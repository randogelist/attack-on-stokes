# Zeta(3): cross-inference and the exponential arithmetic frontier

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## Result and evidence scope

The cross-inference constructs an explicit rational family with both
positive exponential error and selected-prime cube cancellation:

\[
\boxed{\mathcal S_n=
\frac{99873\widetilde r_n-98504\widetilde r_{2n}}{1369}.}
\]

Here \(\widetilde r_n\) is the existing reflected readout of the actual
reciprocal-cube annihilator. The compact Euler determinant borrowed from
the zeta(7) construction is exactly this reflected family at zero shift.
The new combination joins that analytic structure to the actual
cube-dilation theorem. It does not import an irrationality endpoint.

The independent irrationality proof remains open. The new results in this
batch are independently reviewed paper proofs and source identifications.
There was no new Lean submission or native execution. The previously
recorded continuation remains at ten named edges and nine named bridges,
with its latest B9 evidence on E3 and E4 unchanged. Those counts and their
scope are recorded in the
[anchored admission spine](ZETA3_ANCHORED_ARITHMETIC_ADMISSION_SPINE.json).

The three complete derivations are:

| Document | Constructed result |
| --- | --- |
| [Compact Euler cross-inference](ZETA3_EULER_COMPACT_CROSS_INFERENCE.md) | Exact Euler/reflected identity, exponential anchored family, prime-cube cancellation, and explicit clearing obstructions |
| [Witness transport cross-inference](ZETA3_WITNESS_TRANSPORT_CROSS_INFERENCE.md) | Exact reduced Möbius invariant and a separate denominator-wise interval certificate |
| [AHVR/HVR/Gram cross-inference](ZETA3_AHVR_HVR_GP_ARITHMETIC_CROSS_INFERENCE.md) | Actual finite von Mangoldt–Laguerre readout and quantitative amplification/content requirements |

The principal source inspection used attack-on-stokes commit
1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf. A subsequent read also checked the
concurrent framework denominator reassembly and its explicit input at
547092eb5cbff07c81dcfac0d09c4b8445cd14b4, as distinguished in Section 5.
The existing provider observation
remains 286f544daf68c3dbb0aba5f3493f105d92157d78. Later publication of these
notes does not change the inspected source or promote any paper claim to a
native pass.

## 1. The structural cross-identification

Let \(p_n\) be the actual rational polynomial satisfying

\[
p_n(1)=1,\qquad
\int_0^1 t^j p_n(t)\,d\nu(t)=0\quad(0\le j<n),
\qquad d\nu(t)=\tfrac12\log^2t\,dt.
\]

Its moments are \(\int t^k\,d\nu=(k+1)^{-3}\). This is the unchanged
reciprocal-cube system. The original rational root reads harmonic sums
at the normalization point \(+1\), and its error has quartic decay.

The finite Euler transform instead gives rational partial sums

\[
L_J=\frac43\sum_{j=0}^{J-1}2^{-j-1}
       \sum_{k=0}^j(-1)^k\binom jk(k+1)^{-3},
\]

and the exact positive measure

\[
\zeta(3)-L_J=\int_0^{1/2}y^J\,d\tau(y),\qquad
d\tau(y)=\frac23\frac{\log^2(1-2y)}{1-y}\,dy.
\]

For the rational determinant pencil
\(\det[X-L_{J+i+j}]_{0\le i,j\le m}\), let its unique root be
\(\rho_{J,m}\). Positive quadratic minimization gives

\[
\zeta(3)-\rho_{J,m}
=\min_{\deg q\le m,\ q(1)=1}
       \int_0^{1/2}y^Jq(y)^2\,d\tau(y)>0.
\]

At \(J=0\), substitute \(y=(1-t)/2\). The normalization becomes
evaluation at \(-1\), and the unique minimizer is
\(q(y)=p_m(1-2y)/p_m(-1)\). Consequently

\[
\boxed{\rho_{0,m}=\widetilde r_m.}
\]

This identifies the mechanism behind exponential decay: the
normalization point lies outside the support of the positive measure.
It also prevents counting the zero-shift Euler and reflected readouts
as two independent approximation families.

Write

\[
\lambda=3+2\sqrt2,\qquad R=\lambda^2=17+12\sqrt2.
\]

The Chebyshev trial gives

\[
0<\zeta(3)-\rho_{J,m}
<\frac{16}{3}\,2^{-J}R^{-m}.
\]

These are actual cube-moment identities. The generic positive-matrix
minimum and rank-one determinant modules have existing native work
evidence from the zeta(7) work. Their new zeta(3) measure adapter,
reflection identity, and Chebyshev specialization remain paper-only.
The exact donor/source comparison is recorded in Section 10 of the
compact Euler note.

## 2. Combining exponential decay with the zero seed

The exact first two reflected values are

\[
\widetilde r_1=\frac{32}{27},\qquad
\widetilde r_2=\frac{14796}{12313}.
\]

Their anchored combination is the displayed \(\mathcal S_n\). Its
weights sum to one, and

\[
99873\widetilde r_1-98504\widetilde r_2=0.
\]

Thus \(\mathcal S_1=0\). Writing
\(\widetilde E_n=\zeta(3)-\widetilde r_n\), strict monotonicity of the
reflected roots gives

\[
0<\widetilde E_{2n}<\widetilde E_n,\qquad
\widetilde E_n<
\zeta(3)-\mathcal S_n<
\frac{99873}{1369}\widetilde E_n.
\]

The existing all-order reflected estimates therefore imply

\[
\boxed{
\frac{R^{-n}}{294912n^9}
<\zeta(3)-\mathcal S_n
<390R^{-n}
}\qquad(n\ge1),
\]

\[
\boxed{\lim_{n\to\infty}
(\zeta(3)-\mathcal S_n)^{1/n}=R^{-1}.}
\]

In addition, \(\mathcal S_n>0\) for \(n\ge2\). Thus its only positive
integer zero index is \(n=1\). These conclusions use exact inequalities,
not numerical extrapolation.

The actual coefficient-dilation theorem also transfers through the
alternating harmonic readout. For each fixed \(m\), outside its explicit
finite prime exceptions,

\[
p^3\widetilde r_{mp}-\widetilde r_m\in p^3\mathbb Z_{(p)}.
\]

Applying this at \(m=1,2\) and using the zero seed proves

\[
\boxed{p\nmid\operatorname{den}(\mathcal S_p)}
\]

for every prime outside

\[
\mathcal E=\{p\text{ prime}:
 p\le4\ \text{or}\ p\mid7\cdot37\cdot4105\cdot12313\}.
\]

More precisely, if \(\widetilde q_n=\operatorname{den}(\widetilde r_n)\),

\[
\boxed{\operatorname{den}(\mathcal S_p)\mid
\frac{1369\,\operatorname{lcm}(\widetilde q_p,\widetilde q_{2p})}{p^3}.}
\]

The quotient is an integer: the least common multiple has exact
p-exponent three. This removes the selected prime cube from the joint
denominator; it gives no bound on its other factors.

The mathematical dependencies are:

~~~mermaid
flowchart TD
  C["Actual cube polynomial"] --> F["Reflected readout"]
  C --> D["Cube dilation"]
  M["Positive matrix minimum"] --> E["Compact Euler roots"]
  E -->|"zero-shift identity"| F
  F --> S["Exponential anchored family"]
  D --> S
  S --> H["Open reduced-height estimate"]
~~~

The arrows record paper deductions and existing source dependencies.
They are not new native bridge receipts.

## 3. The remaining arithmetic target has a different scale

For the earlier anchored family \(T_n\), the native two-sided bounds give

\[
\frac1{540n^5}<\zeta(3)-T_n<\frac{600}{n^5}.
\]

Thus direct small integer forms from that stream are equivalent to an
unbounded subsequence with
\(\operatorname{den}(T_n)=o(n^5)\).

For the new sequence put
\(q_n=\operatorname{den}(\mathcal S_n)\) and
\(e_n=\zeta(3)-\mathcal S_n\). A concrete sufficient goal is

\[
\boxed{\exists\,n_j\to\infty:\quad q_{n_j}/R^{n_j}\longrightarrow0.}
\]

It implies \(0<q_{n_j}e_{n_j}\to0\). Under a rationality hypothesis
\(\zeta(3)=a/b\), the positive integer
\(bq_{n_j}\zeta(3)-bq_{n_j}\mathcal S_{n_j}\) would then tend to zero.
This is the required contradiction. A strict exponential denominator
growth rate below \(R\), even just along good primes, would suffice.

There is an exact finite version. For an integer denominator bound
\(B\ge1\), a verified inequality

\[
\boxed{390Bq_n<R^n}
\]

excludes every rational value of the target with reduced denominator
at most \(B\). Existence of successful indices for unbounded \(B\)
has not been proved.

The sufficient condition \(q_n=o(R^n)\) is not asserted to be necessary.
The lower error bound has a factor \(n^{-9}\), and no full asymptotic
prefactor has been derived. What is exactly necessary for this stream
to supply small forms is \(q_ne_n\to0\) along a subsequence.

Changing the analytic threshold from polynomial to exponential is a
substantive structural improvement. It does not compare the actual
reduced denominator growth of the two different streams.

## 4. Two normalizations whose failure is now proved

The compact Euler note accounts for the cost of the available
normalizations instead of inferring arithmetic decay from a real bound.

First, let \(D_n\) be the existing primitive reflected integer clearer
and \(J_n=D_n\widetilde E_n\). The previous all-order analysis gives

\[
\liminf J_n^{1/n}\ge16/\lambda>1.
\]

The integer \(K_n=1369\operatorname{lcm}(D_n,D_{2n})\) clears the new
sequence. At every good prime, \(K_p/p^3\) still clears it, but

\[
\frac{K_p}{p^3}e_p>
\frac{1369J_p}{p^3}\longrightarrow+\infty.
\]

The prime-cube saving is real; its polynomial size cannot alter this
exponential lower growth rate. Further reduction could still remove
large common factors, which is exactly the unproved content question.

Second, the explicit Chebyshev trial has a uniform raw-form obstruction
even when both its shift and degree grow. Set

\[
N=J+2m,\quad
G_N=3\cdot2^N\operatorname{lcm}(1,\ldots,N)^3.
\]

The corresponding integer linear form equals
\(G_N\int y^JT_m(4y-1)^2\,d\tau(y)\), and for \(N\ge1\),

\[
\boxed{
G_N\int y^JT_m(4y-1)^2\,d\tau(y)
\ge\frac{\pi-3}{384}\,2^{J+8m-3}.}
\]

It diverges whenever \(J+m\to\infty\). The denominator
\(T_m(3)^2\) responsible for the small normalized error cancels out when
this particular form is cleared. Neither obstruction is a lower bound
for the fully reduced determinant-root denominator.

## 5. What the witness and AHVR/HVR routes contribute

### Fixed Möbius transformations preserve the arithmetic difficulty

For \(M(t)=(at+b)/(ct+d)\), with integer coefficients,
\(\Delta=ad-bc\ne0\), and \(cx+d\ne0\), take reduced \(t_n=u_n/q_n\).
Let

\[
g_n=\gcd(|au_n+bq_n|,\ |cu_n+dq_n|).
\]

The adjugate identity and \(\gcd(u_n,q_n)=1\) prove
\(g_n\mid|\Delta|\). Once the rational approximant avoids the pole,

\[
\boxed{
\operatorname{den}(M(t_n))\,|M(x)-M(t_n)|
=\frac{|\Delta|}{g_n|cx+d|}
q_n|x-t_n|.}
\]

If \(t_n\to x\), poles are eventually absent. The two sides tend to zero
along exactly the same unbounded subsequences. This covers the actual
HVR affine map and fixed rank-one map in the inspected frontier source.
It explains why their witness-preserving formulas cannot themselves
construct a missing witness. Varying the map changes the problem and
requires a separate analysis.

### The prime-power readout is exact, with a specific missing bound

For any actual finite harmonic readout
\(R_N=\sum_{i=0}^N b_iH_i^{(3)}\), set
\(t_\ell=\sum_{i=\ell}^N b_i\). Then

\[
\boxed{
R_N=t_1+
\sum_{d=2}^N\frac{\Lambda(d)}{d^3}
\sum_{1\le a\le\lfloor N/d\rfloor}\frac{t_{da}}{a^3\log(da)}.}
\]

This follows from \(\sum_{d\mid\ell}\Lambda(d)=\log\ell\).
Finite interpolation embeds these weights exactly in the actual
Dirichlet–Laguerre windows. The interpolation is over the real numbers,
however, and supplies neither a controlled integer lattice nor a bound
for its growing coefficients. Its common cutoff also differs from the
HVR packet's diagonal cutoff.

The AHVR/HVR note proves a quantitative consequence. For the specified
unreduced anchored \(T_p\) clearer, the positive form exceeds
\(2^{12p-3}/(540p^8)\). A domination of that unreduced form by one fixed
subexponential HVR packet at depth \(O(p)\) requires amplification with
lower exponential rate at least \(12\log2\). If the reduced form is
instead dominated with subexponential amplification, its exact removed
integer content must have lower exponential rate at least \(12\log2\).
When both amplification and content removal may be exponential, the
argument constrains their combined rate. The needed actual content
estimate is not present in the inspected donor types.

The sharp AHVRPNT donor explicitly contains a standing axiom. Its
historical reconstruction theorem has an AHVR premise. The HVR
interfaces inspected are conditional or datumwise; the selected Gram
and phase receivers retain their own readout/completeness/growth inputs.
Their exact statements, pins, and limitations are documented in the
source-audit note.

### The new framework denominator bridge has a specific receiver

The subsequent
[framework reassembly](https://github.com/randogelist/attack-on-stokes/blob/547092eb5cbff07c81dcfac0d09c4b8445cd14b4/attack-on-zeta/zeta3-framework/bridges/DENOMINATOR_REASSEMBLY_B_TIER.md)
gives another concrete connection. Its selected principal input is
\(|\psi(n)-n|\le C(L+\log n)^2\sqrt n\). Finite prime factorization gives
\(\log\ell_n=\psi(n)\), so the input implies
\(\ell_n^3<21^n\) eventually. The retained Beukers family has
\(\ell_n^3JJ_n\in\mathbb Z+\mathbb Z\zeta(3)\) and
\(0<JJ_n\le2\zeta(3)\,24^{-n}\). These particular inputs therefore give
shrinking positive forms bounded by \(2\zeta(3)(7/8)^n\).

That is a valid paper composition relative to its specified principal
input and retained Beukers identities. Its
[NativeArithmetic source](https://github.com/randogelist/attack-on-stokes/blob/547092eb5cbff07c81dcfac0d09c4b8445cd14b4/attack-on-zeta/OddZetaConditional/Zeta3Framework/NativeArithmetic.lean)
declares the principal input as an explicit axiom and reports no native
compiler result. The bridge does not replace the retained Beukers family.

The same LCM theorem can bound a known LCM factor in our construction, but
does not identify the fully reduced denominator of \(\mathcal S_n\).
Its two constituent orders are \(n\) and \(2n\), so their natural harmonic
clearing reaches \(\ell_{2n}^3\), alongside the primitive coefficient
normalization. A budget indexed by \(2n\) cannot be silently used as one
indexed by \(n\). The content estimates required to remove those costs
are still absent. This is the precise point where the new framework
bridge and the present independent family have different receivers.

### Moving-phase uniformity is a real additional condition

There is a direct elementary check on an unrestricted phase transfer.
Let \(\psi(X)=\sum_{\ell\le X}\Lambda(\ell)>0\) for \(X\ge2\), and
write \(e(t)=\exp(2\pi i t)\). Positivity gives

\[
\left|
\frac{\sum_{\ell\le X}\Lambda(\ell)e(\ell/p)}{\psi(X)}-1
\right|
\le\frac{2\pi X}{p}.
\]

Thus, along \(X=o(p)\), this normalized sum tends to one, even though
the phase \(1/p\) is nonzero. Any uniform cancellation claim over moving
phases must specify an actual phase-separation range. This statement
does not contradict an estimate whose hypotheses exclude these phases.

The pinned
[small-circle calibration](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/calibration/ZETA3_ZETA5_SMALL_CIRCLE.md)
already assumes an irrationality-type bound. Such a bound excludes every
rational value of its target. It can calibrate a known target's phase
behavior, but cannot supply an independent proof of that target's
irrationality.

## 6. Positive exponential approximation alone does not force irrationality

The distinction can be made with an exact countermodel to the generic
analytic inference. Take \(d\tau_0(y)=2\,dy\) on \((0,1/2)\), whose mass
is the rational number one. Its moments and partial values are

\[
E_J=\frac1{2^J(J+1)},\qquad L_J^{(0)}=1-E_J.
\]

The same full-support Hankel matrices are positive definite. Their
rational rank-one pencils have rational roots \(\rho_{J,m}^{(0)}<1\)
and the same normalized-minimum formula. The same Chebyshev trial gives

\[
0<1-\rho_{J,m}^{(0)}
\le\frac{2^{-J}}{T_m(3)^2}.
\]

Nevertheless, writing the root as \(a/q\) in lowest terms,

\[
q(1-\rho_{J,m}^{(0)})=q-a\in\mathbb Z_{>0}.
\]

It can never tend to zero. This countermodel preserves the generic
positive compact-moment, determinant, and exponential-error structure.
It does not preserve the actual reciprocal-cube moments. A successful
proof must therefore use an additional property of those actual
moments, such as a content theorem or an exact arithmetic exclusion.

## 7. A distinct route remains: denominator-wise exclusion

There is a valid alternative to bounding the denominator of one fixed
approximant stream. The native \(T_n\) bounds give strict rational
intervals

\[
L_n=T_n+\frac1{540n^5},\qquad
U_n=T_n+\frac{600}{n^5}.
\]

For a fixed positive denominator \(m\), the exact finite certificate is

\[
\boxed{\lfloor mL_n\rfloor+1\ge mU_n.}
\]

It is equivalent to the absence of an integer in the open interval
\((mL_n,mU_n)\), and therefore excludes every rational \(a/m\).
The witness note converts it to the existing native rational checker's
integer remainder inequality, including equality at the excluded
endpoints.

For strict intervals converging to the target, success for every fixed
\(m\) is equivalent to irrationality. This is a sound certificate
architecture, not a proof of success. A useful next theorem would
construct indices and prove that the actual residues pass, without
assuming irrationality or using an already known irrationality measure.

## 8. Next independent edges and eventual bridge

The next substantive formalization can preserve the required order:

1. Construct an actual reflected/Euler edge: the cube-polynomial
   readout, its exact positive error, compact minimum, and exponential
   upper bound.
2. Independently construct the actual local-ring cube-dilation edge:
   invert the scaled cube matrix, prove coefficient integrality before
   reduction, and transfer through the alternating harmonic readout.
3. Only after both prerequisites have matching native evidence, connect
   them in a bridge for the explicit \(\mathcal S_n\), its strict error
   bounds, and its good-prime denominator cancellation.

This describes prospective native work. No new edge/bridge count,
build signal, or certification is assigned by this paper batch.

At the mathematical level the open requirement is now precise:
control the fully reduced height or the actual integer content of the
exponential family sufficiently to produce small positive integer
forms; alternatively prove cofinal success of the exact rational
exclusion tests. The fixed Möbius map, generic positive measure, and
uncontrolled real prime-window conversion have been shown insufficient
to supply that requirement by themselves.

The separate recovered Apéry–Beukers package remains a classical
baseline. No novelty or independence from every known construction is
proved by these cross-identifications. In particular, importing that
package's irrationality endpoint would leave the arithmetic theorem for
the present independent candidate unproved.
