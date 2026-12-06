# CONJECTURE_ZETA_ODD: exterior moment approximation and the exact GGH packet

Branch: main  
Target: B-Tier  
Source inspection: `randogelist/attack-on-stokes@926f9d9a748fa7ed10087f834a2ff391873fc35b`

This note identifies the fixed canonical family more precisely than a
diagonal operator encoding of its arithmetic costs. The roots are finite
Gauss–Padé readouts of explicit reciprocal-power moment measures. Their
errors are exterior Christoffel minima. After the actual reduced
denominator is inserted, a second, rational Hilbert realization is an
exact instance of the project's `packetScore_completion` and
`packetScore_optimum` theorems.

The two operators have different roles. The moment compression explains
the rational approximants and their analytic errors. The denominator
weighted Hilbert metric explains the exact arithmetic admission cost.
An ordinary positive GGH floor supplies no estimate forcing this cost
to zero.

**Evidence scope.** The pinned Lean declarations cited below have their
existing source and work-check status. The new uniform change of variables,
Gauss–Padé identification, and explicit Hilbert instances in this note are
paper derivations. No new Lean transport theorem or native pass is claimed.
No research axiom is added. Native evidence for individual source modules
is recorded separately; this note does not prove the conjecture.

## 1. Fixed family and the constructed moment theorem

Fix \(k\ge1\), put \(s=2k+1\), and write

\[
\alpha_k=\zeta(2k+1),\qquad
c_k=\frac{2^{2k}}{2^{2k}-1}.
\]

Let \(L_{k,J}\) and \(\rho_{k,J,n}\) denote the literal canonical Euler
partial sum and determinant root from [OddZetaEulerHankel][canonical].
Here \(n\ge0\) is the degree index, and the original pencil has dimension
\(n+1\). Set \(e_{k,J,n}=\alpha_k-\rho_{k,J,n}\).

The actual all-odd construction supplies the scalar moment identity,
positive Gram form, attained minimum, and half contraction:

\[
\begin{aligned}
\alpha_k-L_{k,J}
 &=c_k\int_0^\infty
 \frac{t^{2k}e^{-t}}{(2k)!(1+e^{-t})}
 \left(\frac{1-e^{-t}}2\right)^Jdt,\\
e_{k,J,n}
 &=\min_{\substack{\deg P\le n\\P(1)=1}}
 c_k\int_0^\infty
 \frac{t^{2k}e^{-t}}{(2k)!(1+e^{-t})}
 \left(\frac{1-e^{-t}}2\right)^J
 P\!\left(\frac{1-e^{-t}}2\right)^2dt>0,\\
0<e_{k,J+1,n}&\le\frac12e_{k,J,n}.
\end{aligned}
\tag{1}
\]

The relevant declarations are
`OddZetaEulerAnalytic.eulerError_moment_readout`,
`OddZetaEulerMomentConstruction.canonicalGramProviders`, and
`OddZetaEulerStructure.rootError_eq_reciprocal`,
`rootError_attained`, and `rootError_half_contraction`.
Their inputs and actual polynomial coordinates are in the
[analytic][analytic], [moment][moments], and [finite structure][structure]
modules. The new uniform closure constructs the intermediate structural
record; it is not an extra caller assumption in the selected implication.

## 2. A uniform exterior Christoffel identification

Make the concrete change of variables \(u=e^{-t}\). Define

\[
d\nu_k(u)=\frac{(-\log u)^{2k}}{(2k)!}\,du,
\qquad
d\nu_{k,J}(u)=(1-u)^Jd\nu_k(u),
\qquad 0<u<1.
\tag{2}
\]

The Gamma integral gives all their moments explicitly:

\[
\begin{aligned}
\int_0^1u^r\,d\nu_k(u)&=\frac1{(r+1)^{2k+1}},\\
m_r^{k,J}:=\int_0^1u^r\,d\nu_{k,J}(u)
 &=\sum_{a=0}^J(-1)^a\binom Ja\frac1{(r+a+1)^{2k+1}}\in\mathbb Q.
\end{aligned}
\tag{3}
\]

The affine polynomial substitution \(Q(u)=P((1-u)/2)\) preserves degree
and takes \(P(1)=1\) exactly to \(Q(-1)=1\). Therefore (1) becomes

\[
\boxed{
e_{k,J,n}=c_k2^{-J}
\Lambda_n\!\left(\frac{d\nu_{k,J}(u)}{1+u},-1\right),
}
\tag{4}
\]

where

\[
\Lambda_n(\tau,x)=
\min_{\deg Q\le n,\,Q(x)=1}\int Q^2\,d\tau.
\]

Thus the canonical Euler roots use the exterior evaluation point \(-1\)
for the reciprocal-power moment measure, with the explicit polynomial
weight \((1-u)^J\). They are not the endpoint-at-\(+1\) approximants.

Let \(\pi_{k,J,n}\) be the monic degree-\(n\) orthogonal polynomial for
\(\nu_{k,J}\). Its coefficients are rational: its defining linear system
has the rational moments (3) and a positive definite Gram matrix.
Moreover \(\pi_{k,J,n}(-1)\ne0\). Otherwise it would equal \((1+u)V\)
with \(\deg V<n\), contradicting
\(\int(1+u)V^2d\nu_{k,J}>0\) and orthogonality.

The unique minimizer in (4) is

\[
Q_*(u)=\frac{\pi_{k,J,n}(u)}{\pi_{k,J,n}(-1)}.
\tag{5}
\]

Indeed every other admissible \(Q\) satisfies
\(Q-Q_*=(1+u)V\), with \(\deg V<n\). Orthogonality eliminates the cross
term and gives the exact completion

\[
\int\frac{Q^2}{1+u}\,d\nu_{k,J}
=\int\frac{Q_*^2}{1+u}\,d\nu_{k,J}
 +\int\frac{(Q-Q_*)^2}{1+u}\,d\nu_{k,J}.
\tag{6}
\]

For \(k=1,J=0\), (4)–(5) are precisely the reflected reciprocal-cube
construction already identified on paper in
[ZETA3_EULER_COMPACT_CROSS_INFERENCE][cube-compact] and
[ZETA3_NEGATIVE_EVALUATION_AND_BLOCK_OBSTRUCTION][cube-negative]:

\[
\boxed{\rho_{1,0,n}=\widetilde r_n.}
\tag{7}
\]

This equality concerns the reflected readout, not the original cube root
\(r_n\). For example both sides of (7) at \(n=1\) are \(32/27\).
The [global orthogonal-polynomial spine][cube-global] supplies the
corresponding exterior error rate and records the separate reduced-height
barrier. Formula (4) extends the same exact geometry to every odd weight
and every canonical shift.

### The existing all-exponent Euler operator really applies

The module name `Zeta3EulerMomentBridge` contains a general theorem:

```lean
moment_euler_iterate_eval_one (k : ℕ) (p : ℚ[X]) :
  moment k ((euler^[k]) p) = p.eval 1
```

Here `euler p = X * p.derivative + p`, and the separately defined
functional sends \(X^r\) to \((r+1)^{-s}\). These are actual declarations in
[Zeta3EulerOperatorEdge][euler-operator],
[Zeta3ReciprocalMomentEdge][reciprocal-edge], and
[Zeta3EulerMomentBridge][euler-bridge]. Taking \(s=2k+1\) identifies the
finite functional for (2)–(3) with the existing all-exponent ladder.
The shifted functional is simply \(p\mapsto\operatorname{moment}(2k+1)
((1-X)^Jp)\). This is an exact finite algebraic attachment; the ladder
itself contains no reduced-denominator estimate.

## 3. Rational Galerkin and Gauss–Padé matrices for the literal root

Fix \(k,J\), suppress those indices, and take \(n\ge1\). Put

\[
A=[m_{i+j}]_{0\le i,j<n},\qquad
B=[m_{i+j+1}]_{0\le i,j<n},\qquad
b=(m_i)_{0\le i<n},\qquad D=A+B.
\tag{8}
\]

All entries are rational. The measure is positive throughout \((0,1)\),
so \(A,B,A-B,D\) are positive definite.

Consider \(f(u)=1/(1+u)\) in the Hilbert space with squared norm

\[
\|h\|^2=\int(1+u)h(u)^2\,d\nu_{k,J}(u).
\]

Its orthogonal projection onto polynomials of degree below \(n\) is
\(q_n(u)=\sum_{i<n}(D^{-1}b)_iu^i\). Consequently

\[
\begin{aligned}
S_n&:=\|q_n\|^2=b^TD^{-1}b,\\
S_\infty-S_n
 &=\|f-q_n\|^2
 =\frac1{\pi_n(-1)^2}
   \int\frac{\pi_n(u)^2}{1+u}\,d\nu_{k,J}(u),\\
S_\infty&=\int\frac{d\nu_{k,J}(u)}{1+u}.
\end{aligned}
\tag{9}
\]

The residual formula follows explicitly from
\(f-q_n=\pi_n(u)/(\pi_n(-1)(1+u))\). Combining (4) and (9) yields a
finite rational formula for the same frozen root:

\[
\boxed{
\rho_{k,J,n}=L_{k,J}+c_k2^{-J}b^T(A+B)^{-1}b.
}
\tag{10}
\]

At \(n=0\), use empty matrices and \(S_0=0\), so \(\rho_{k,J,0}=L_{k,J}\).

The multiplication compression \(T_n=A^{-1}B\) is self-adjoint in the
\(A\)-inner product. It satisfies \(0<T_n<I\), and

\[
S_n=\langle 1,(I+T_n)^{-1}1\rangle_A,
\qquad \tfrac12I<(I+T_n)^{-1}<I.
\tag{11}
\]

This is a fixed, explicit moment operator. In particular its resolvent
is uniformly separated from a singularity at the evaluation point.

For completeness, for \(z\notin[0,1]\), define the Markov transform and
its finite readout by

\[
F(z)=\int\frac{d\nu_{k,J}(u)}{z-u},\qquad
F_n(z)=b^T(zA-B)^{-1}b.
\]

The natural determinant denominator satisfies
\(\det(zA-B)=\det(A)\pi_n(z)\). Orthogonality gives the exact error identity

\[
F(z)-F_n(z)=
\frac1{\pi_n(z)^2}
\int\frac{\pi_n(u)^2}{z-u}\,d\nu_{k,J}(u).
\tag{12}
\]

To see this directly, let \(q_z\) have coefficient vector
\((zA-B)^{-1}b\). The defining linear system says that
\(1-(z-u)q_z(u)\) is orthogonal to every polynomial of degree below
\(n\). Its value at \(u=z\) is one, so it equals
\(\pi_n(u)/\pi_n(z)\). Thus \(F_n=\int q_z\,d\nu_{k,J}\).
Orthogonality against the degree-below-\(n\) polynomial
\((\pi_n(z)-\pi_n(u))/(z-u)\) now gives (12).
Its expansion at infinity matches the
first \(2n\) moments, so \(F_n\) is exactly the \([n-1/n]\) Padé
approximant there. Equivalently it is the \(n\)-node Gauss quadrature
resolvent. At \(z=-1\), \(F_n(-1)=-S_n\), which proves the claimed
Gauss–Padé interpretation of (10).

Thus analytic convergence is a concrete Galerkin projection problem for
reciprocal-power moments. The conjecture additionally asks that the
projection error beat an actual reduced rational denominator.

## 4. The exact height condition in these coordinates

For one canonical adjacent pair write

\[
\rho_0=\rho_{k,J,n},\quad \rho_1=\rho_{k,J+1,n},\quad
q_1=\operatorname{den}(\rho_1),\quad
\delta=\rho_1-\rho_0=e_0-e_1,\quad \gamma=q_1\delta.
\]

Half contraction gives

\[
\tfrac12q_1e_0\le\gamma<q_1e_0.
\tag{13}
\]

For each fixed weight, cofinal admission is therefore exactly

\[
\boxed{
\inf_{J,n}
q_{k,J+1,n}\,c_k2^{-J}
\Lambda_n\!\left(\frac{d\nu_{k,J}}{1+u},-1\right)=0.
}
\tag{14}
\]

The denominator in (14) is the **advanced root's denominator**, while
the Christoffel minimum is at the previous shift. This matches the
existing
`ADJACENT_ADMISSION_IFF_PREVIOUS_ERROR_ADMISSION` theorem in
[UniformAdjacentAdmission][admission]. A bound for the wrong denominator
is not this exact receiver.

For a concrete sufficient quantitative target, the Chebyshev trial gives

\[
e_{k,J,n}\le\frac{c_k2^{-J}}{T_n(3)^2},
\qquad T_n(3)=\frac{(3+2\sqrt2)^n+(3-2\sqrt2)^n}{2}.
\tag{15}
\]

The trial polynomial is \(T_n(2u-1)/T_n(-3)\); its value at \(-1\) is one,
its numerator has absolute value at most one on \([0,1]\), and the
unscaled measure in (4) has mass at most one. Hence a prescribed path
with

\[
\frac{q_{k,J+1,n}}{2^JT_n(3)^2}\longrightarrow0
\tag{16}
\]

is sufficient for admission at that weight. Formula (14) is sharper and
exact; (16) uses a particular trial bound.

The existing [seventh-zeta minor/gcd note][degree-gcd] gives the exact
positive determinant factorization and identifies the advanced primitive
gcd which remains in \(\gamma\). Positivity or a small real determinant
does not bound that gcd. The [cube global spine][cube-global] likewise
shows that exponential exterior error improvement can coexist with
growth of a specified primitive unreduced integer form. Those results
explain why the finite moment and operator identities do not by
themselves establish (14).

The companion [arithmetic identification research note][arithmetic-new]
extends the exact primitive-minor calculation to every odd weight.
In its notation,
\(\gamma=U_{J,n+1}U_{J+1,n}/(g_{J+1,n}V_{J,n})\).
This is the integer content of the same height-weighted Christoffel
condition, rather than a second independent conjecture.

## 5. Literal specialization of the project's GGH completion theorem

Return to the \((n+1)\)-dimensional canonical error matrix
\(H=[\alpha_k-L_{k,J+i+j}]\), the rational matrix
\(L=[L_{k,J+i+j}]\), and the all-ones vector \(v\). Define

\[
R=\rho_1vv^T-L=H-e_1vv^T,\qquad Q=q_1R.
\tag{17}
\]

The attained minimum gives \(e_0(v^Ta)^2\le a^THa\) for every \(a\).
Together with \(e_1\le e_0/2\), this proves

\[
\tfrac12H\preceq R\preceq H,\qquad
\min_{v^Ta=1}a^TQa=q_1(e_0-e_1)=\gamma>0.
\tag{18}
\]

Thus \(Q\) is an explicitly rational positive definite matrix, without
an arithmetic-admission premise. Let

\[
c=\frac{Q^{-1}v}{v^TQ^{-1}v}\in\mathbb Q^{n+1},\qquad
g=v^TQ^{-1}v=\frac1\gamma.
\]

Equip \(X=\mathbb R^{n+1}\) with the \(Q\)-inner product, take \(Y=\mathbb R\)
with its usual norm, and define the bounded readout

\[
\mathcal L(a)=v^Ta,\qquad \mathcal L^*(r)=rQ^{-1}v.
\]

The corresponding dual variational gain is exact:

\[
g=\|\mathcal L\|^2
 =\max_a\{2v^Ta-a^TQa\}
 =\frac1\gamma.
\]

Completing the square in the \(Q\)-metric attains the maximum at the
rational vector \(Q^{-1}v\). Thus the finite admission \(B\gamma<1\)
also means that this particular denominator-normalized readout has
squared operator norm greater than \(B\).

For residual \(r=1\), the actual resolvent equation is solved by

\[
z=\frac1{1+g}=\frac\gamma{1+\gamma},\qquad
\mathcal L\mathcal L^*z+z=1.
\tag{19}
\]

The project's `packetScore` is exactly

\[
\operatorname{packetScore}(\mathcal L,1,a)
=1-(1-v^Ta)^2-a^TQa.
\]

Its [DualGP][dualgp] theorem `packetScore_completion` specializes to

\[
\boxed{
\operatorname{packetScore}(\mathcal L,1,a)
 +(a-a_*)^T(Q+vv^T)(a-a_*)=\sigma,
}
\tag{20}
\]

where

\[
a_*=(Q+vv^T)^{-1}v=\sigma c,\qquad
\boxed{\sigma=\frac1{1+\gamma}}.
\tag{21}
\]

This follows by substituting the explicit Hilbert space, readout,
adjoint, and resolvent solution into an existing theorem body. It does
not substitute an unrelated scalar for a native normal mass:

\[
\langle1,\mathcal L\mathcal L^*z\rangle=\sigma.
\]

The same file's `packetScore_optimum` gives equality at \(a_*\), and
`packetScore_le_normalMass` bounds every other correction. Both optimizer
and score are rational in the original coordinates.

### An actual finite library and an exactly calibrated spectral packet

The one-vector library

\[
\mathfrak e=\frac c{\sqrt\gamma}
\]

is orthonormal in the \(Q\)-norm. Coefficient \(\sigma\sqrt\gamma\)
reproduces \(a_*\), so the finite-library tail in
`finitePacket_of_resolvent_tail` is exactly zero.
The same instance fits the finite-dimensional optimizer theorem
`AttackOnStokes.Bridges.B05.ofFiniteLibrary` in the
[B05 source][b05].

There is also a literal instance of
`FiniteSpectralMassPacket` from [SpectralProvider][spectral]: use size one,
node \(\sigma\), weight one, hot set the whole index set, parameters
\(\delta_{\rm packet}=\sigma\), \(\theta=1\), residual squared norm one,
and mass \(\sigma\). Its `moment_calibration` field is (19)–(21).
All other fields follow from \(0<\sigma<1\).

These are complete mathematical instances of the actual interfaces.
The corresponding Hilbert structures and constructor applications have
not been added as new Lean declarations in this note.

## 6. What this attachment receives, and what it does not supply

The exact finite and cofinal criteria are

\[
B\gamma<1
\iff\sigma>\frac B{B+1}
\iff\exists a\in\mathbb Q^{n+1},\quad
\operatorname{packetScore}(\mathcal L,1,a)>\frac B{B+1},
\tag{22}
\]

\[
\boxed{
\mathrm{CONJECTURE\_ZETA\_ODD}
\iff\forall k\ge1,\quad\sup_{J,n}\sigma_{k,J,n}=1.
}
\tag{23}
\]

The scalar part of (22) is already implemented in
[UniformAdjacentSaturation][saturation]. The Hilbert identification
(17)–(21) explains which concrete packet it measures.

The existing native GGH premise has a different quantitative demand:
one positive fraction \(\eta\) of residual energy, uniformly on the same
orbit, suffices for its conditional target-hit theorem. CZO asks for
fractions arbitrarily close to one across the actual arithmetic blocks.
Every fixed \(Q\succ0\) above already has a positive optimum
\(\sigma>0\), regardless of whether the family saturates.

For example, the scalar model \(\gamma=1\) at every label has score
\(\sigma=1/2\), an exactly calibrated positive spectral packet, and a
bijective linear graph. It fails every positive-budget condition
\(B\gamma<1\). This is a counterexample to deriving saturation from the
generic positive-floor interface, not a counterexample about the fixed
canonical zeta roots.

The generic [FinitePacket][finite-packet] and
[SpectralProvider][spectral] tail bridges use the conservative floor
\(\eta=\sigma/2\) in the zero-tail singleton instance. For (22), the
exact optimum theorem retains the full value \(\sigma\).

Nor does this identify \(\mathcal L\) with the derivative of the native
Sobolev/PDE graph. Such an identification requires its own calibrated
operator and residual transport. The project's
[conditional GGH assembly][ggh-closure] keeps those native orbit,
coverage, and uniqueness hypotheses explicit.

There is a second naming distinction in the twin-prime branch.
[ArithmeticCore][tpc-core] defines `gramDiagonal n` as the binary
indicator of `TwinAt n`, and `gpDiagonal n` as half that indicator.
Its `TPC_IFF_GP_TAIL_FLOOR` works because every positive value is already
the maximal value \(1/2\). The zeta scores in (21) range over \((0,1)\)
and never attain one at a finite block. That binary argument does not
transport to CZO without an additional arithmetic identification.

## 7. Concrete endpoint map and next useful bridge

| Existing endpoint | Exact role here | Further input needed to prove CZO |
|---|---|---|
| `moment_euler_iterate_eval_one` | The reciprocal-power functional for every odd weight lies in the same finite Euler ladder | Reduced-height control for the selected orthogonal/Padé readouts |
| `rootError_eq_reciprocal`, `rootError_attained` | Canonical error is the Christoffel minimum in (4) | Estimate (14), including the advanced reduced denominator |
| `packetScore_completion`, `packetScore_optimum` | Exact rational arithmetic packet (20)–(21) | Saturation of these specific packet optima at one |
| `ofFiniteLibrary` | Optimizer captured by a concrete one-vector isometric library | No extra finite-dimensional existence input; the cofinal arithmetic estimate remains |
| `FiniteSpectralMassPacket`, `finiteSpectralMass_floor` | One-atom packet calibrated to the actual normal mass | A positive floor alone does not give saturation |
| `ADJACENT_ADMISSION_IFF_PREVIOUS_ERROR_ADMISSION` | Exact passage from the height-weighted Christoffel condition to the frozen conjecture | None after (14) has been proved |

The most useful new formal transport would state (4) or (10) for the
canonical roots, then instantiate DualGP by (17)–(21). Neither statement
should contain admission as an input. An independent arithmetic theorem
could then target the explicit finite moments and primitive denominators
in (10), or prove (14) directly. This separates the actual identification
from the still-open quantitative arithmetic claim.

[canonical]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/OddZetaEulerHankel.lean
[analytic]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/OddZetaEulerAnalytic.lean
[moments]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/OddZetaEulerMomentConstruction.lean
[structure]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/OddZetaEulerStructure.lean
[admission]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/UniformAdjacentAdmission.lean
[saturation]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/UniformAdjacentSaturation.lean
[euler-operator]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/Zeta3EulerOperatorEdge.lean
[reciprocal-edge]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/Zeta3ReciprocalMomentEdge.lean
[euler-bridge]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/Zeta3EulerMomentBridge.lean
[cube-compact]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/calibration/ZETA3_EULER_COMPACT_CROSS_INFERENCE.md
[cube-negative]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/calibration/ZETA3_NEGATIVE_EVALUATION_AND_BLOCK_OBSTRUCTION.md
[cube-global]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/calibration/ZETA3_GLOBAL_ORTHOGONAL_ASYMPTOTIC_SPINE.md
[degree-gcd]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/calibration/ZETA7_EULER_DEGREE_ESCAPE_ARITHMETIC.md
[dualgp]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Spine/M04/DualGP.lean
[b05]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/B05.lean
[finite-packet]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Spine/M03/FinitePacket.lean
[spectral]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Spine/M05/SpectralProvider.lean
[ggh-closure]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Spine/M07/ConditionalPackage.lean
[tpc-core]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-tpc/AttackOnTPC/ArithmeticCore.lean
[arithmetic-new]: CZO_ARITHMETIC_IDENTIFICATION_RESEARCH.md
