# CONJECTURE_ZETA_ODD: canonical QQRH, HVR, and AHVRPNT attachments

## Scope and finding

This is a static source and mathematical review of
`randogelist/attack-on-stokes` at
`926f9d9a748fa7ed10087f834a2ff391873fc35b`. Native evidence for individual
source modules is recorded separately; this note makes no new native
transport or certification claim.
Source proof bodies, explicit providers, and admitted endpoint inhabitants
are distinguished below. An inspected proof body is not a new compilation
or certification result.

The arithmetic conjecture has an established conditional irrationality
receiver. The canonical QQRH/HVR/PLSI sources have substantial actual-function
receivers. The unresolved connection between those two families is an
estimate for the **primitive arithmetic content of the literal Euler–Hankel
pencils**. Positivity of a measure, a resolvent representation, or equality
of slope parametrizations does not supply that estimate.

The most concrete proposed bridge is a bound for an actual finite
Riesz/Bernstein cancellation defect against a finite minimum of the
Euler–Hankel arithmetic defects. Section 6 translates that proposal into
an exact determinant/gcd inequality. It is an **OPEN research premise**,
not an implication already supplied by AHVRPNT, PLSI, HVR, or QQRH.

## 1. What the fixed conjecture already means

Write $s=2k+1$, $k\ge1$. Here $n\ge1$ denotes the matrix dimension;
the Lean root's second argument is $n-1$. Let adjacent canonical roots be

\[
\rho_0=\frac{p_0}{q_0},\qquad
\rho_1=\frac{p_1}{q_1},\qquad
\Delta=p_1q_0-p_0q_1>0,
\]

with reduced fractions and positive denominators. Set

\[
\gamma=q_1(\rho_1-\rho_0)=\frac{\Delta}{q_0},\qquad
\sigma=\frac1{1+\gamma},\qquad
d=1-\sigma=\frac{\Delta}{q_0+\Delta}.
\]

The frozen proposition is

\[
\mathcal U=\forall k\ge1\ \forall B\ge1\ \exists(J,n):\ B\gamma_{2k+1,J,n}<1.
\]

The source [OddZetaUniformStructuralClosure.lean][uniform-closure] supplies
the actual positive-error and half-contraction providers using the uniform
moment construction. Its public declaration is

```lean
AttackOnZeta.CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL :
  CONJECTURE_ZETA_ODD → ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k)
```

There is no structural-provider argument at this public endpoint and no
RH/QQRH premise. It does not assert the converse. An irrational number need
not have arbitrarily small denominator-weighted gaps in an arbitrarily
chosen rational approximation family; a converse for this particular
canonical family would itself require proof.

The score, diagonal spectrum, auxiliary resolvent, and cofinal slope
descriptions are useful exact encodings of the same admission condition.
They introduce no independently established canonical zero information.

## 2. Exactly what the QQRH attachment proves

The native definition in [NativeEndpoints.lean][native] is the literal
Riemann-zeta wedge exclusion

\[
\operatorname{QQRH}(m):\quad
0<\Re\rho<1,\quad
|\Im\rho|<m|\Re\rho-\tfrac12|
\quad\Longrightarrow\quad\zeta(\rho)\ne0.
\]

Our arithmetic parameter $m_\beta=\gamma_\beta^{-1/2}$ satisfies

\[
\operatorname{slopeCutoff}(m_\beta)
=\frac{1-m_\beta^2}{1+m_\beta^2}=2d_\beta-1.
\]

The generic proof declarations in
[UniformAdjacentQQRHAttachment.lean][qq-attachment] include:

- `ADJACENT_ADMISSION_IFF_COFINAL_ARITHMETIC_SLOPES`;
- `NATIVE_QQRH_ON_ARITHMETIC_SLOPES_IFF_ALL_SLOPE_QQRH`, with admission and
  positive cost supplied;
- `QQRH_CERTIFIED_ADMISSION_IFF_ADMISSION_AND_ALL_SLOPE_QQRH`.

Accordingly, admission supplies a cofinal set of **parameters**, and a
separate assertion that native QQRH holds at those parameters supplies
all-slope QQRH. Certified admission is precisely a conjunction, not an
implication from either conjunct alone. The conjecture-level composition
is recorded in [ConjectureZetaOddConsequences.lean][consequences].

There is a stronger actual-zero comparison, with no admission premise.
For a designated zero write $\rho-1/2=x+iy$, and set

\[
b_\rho=\frac{x^2}{x^2+y^2},\qquad
b_\Lambda=\sup\bigl(\{0\}\cup\{b_\rho\}\bigr),\qquad
a_s=\inf_\beta d_{s,\beta}.
\]

The central zero is assigned $b_\rho=0$. Then

\[
\operatorname{QQRH}_\Lambda(m)
\iff b_\Lambda\le\frac1{1+m^2},
\qquad
\forall\beta\ \operatorname{QQRH}_\Lambda(m_\beta)
\iff b_\Lambda\le a_s.
\]

The weak inequality preserves the native predicate's open wedge. The
finite Lean obstruction module proves the individual angular-defect and
integer-cone forms; in particular, the latter is
\(\Delta_\beta y^2-q_{0,\beta}x^2\ge0\). See
[UniformAdjacentQQRHObstruction.lean][qq-obstruction] and the on-paper
extensions in [ODD_ZETA_QQRH_SPECTRAL_COMPARISON.md][spectral-note].

The direction matters. Canonical RH gives $b_\Lambda=0$, which makes
$b_\Lambda\le a_s$ true for every positive arithmetic spectrum. It gives
no upper bound on $a_s$. Admission gives $a_s=0$, but supplies no proof of
the separate comparison $b_\Lambda\le a_s$.

The auxiliary arithmetic Herglotz functions and the sparse entire product
in the spectral note remain encodings of the arithmetic data. The sparse
product does give an entire function with genuine integer-multiplicity
zeros escaping to infinity. It does not identify that function with the
canonical completed zeta function or provide its Euler product and
completion factors. The weighted finite Riesz mixture and joint scalar
closure in that note characterize the conjunction of admission and
all-slope QQRH; they do not prove either term of the conjunction.

## 3. Genuine actual-function HVR receivers

The current source offers a substantially better attachment target than
the bare endpoint record.

In [GrandRHHVRActualMomentReadout.lean][actual-moment], define

\[
c_n=\frac1{n!}\left(\frac{d}{dy}\right)^n
       \left(\frac{\Theta'}{\Theta}\right)(0),\qquad
u_n=\frac{c_n}{\kappa(-\kappa)^n}.
\]

For an actual entire $\Theta$ nonzero at zero, the source proves

```lean
HVR_GERM_IFF_ACTUAL_NORMALIZED_MOMENTS
HVR_GERM_IFF_ACTUAL_ZEROTH_CELLS
```

The first states that the actual logarithmic-derivative germ equals the
literal measure resolvent if and only if all actual normalized complex
moments match the endpoint's moments. The second replaces full moment
matching by equality of all zeroth Bernstein cells. Complex equality is
retained, so taking real parts cannot hide an imaginary discrepancy.

The literal resolvent, in
[GrandRHHVRGermContinuation.lean][germ], is

\[
S_H(y)=\kappa\int_{[0,1]}\frac{d\sigma(q)}{1+\kappa qy}.
\]

Theorems `HVR_GERM_CONTINUES_ODE` and
`HVR_GERM_EXCLUDES_DOMAIN_ZEROS` continue the actual germ to the slit
domain and exclude zeros there. The receiving theorem

```lean
SQUARED_HVR_GERM_TO_COMPLETED_ZERO_LINE
```

takes the actual square factorization

\[
F(s)=(s-1/2)^{2m}\Theta((s-1/2)^2)
\]

and the actual germ equality, then concludes that every zero of $F$
lies on the critical line. A family lift additionally requires exact
zero coverage. This is a genuine proof route using actual functions,
but its moment/germ identification is a substantive hypothesis.

[GrandRHHVRHausdorffConstruction.lean][hausdorff] constructs the measure
instead of assuming an already matched endpoint. Its exact row condition
is `CofinalVariationOne`; `COFINAL_VARIATION_ONE_IFF_BERNSTEIN_POSITIVE`
turns this into all-row Bernstein positivity. The receiver

```lean
ACTUAL_SQUARE_ZERO_LINE_OF_COFINAL_VARIATION
```

requires the actual square geometry, positive scale, correct zeroth
normalization, actual-moment reality, and cofinal variation one for those
actual moments. `GRAND_RH_COMPLETED_FROM_INTRINSIC_BERNSTEIN` is the
corresponding family receiver.

Our Euler measure can instantiate generic positive-moment constructions.
That does not establish equality with these particular normalized
derivatives of an actual completion. Nor does it establish variation one
for that completion's independent moment sequence. These are explicit
source boundaries, rather than a missing automatic type coercion.

## 4. Genuine PLSI and AHVRPNT receivers

The following source declarations have proof bodies with the listed
inputs. This table does not claim a fresh transitive kernel audit.

| Source | Declaration | Substantive input retained |
|---|---|---|
| [PoissonLelongCore.lean][pl-core] | `PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE` | `AnalyticProviders D`, including actual divisor/source identities, atom positivity, reflection, and test separation |
| [PoissonLelongTopLevel.lean][pl-top] | `GLOBAL_PLSI_CONSERVATION_IFF_ZERO_LINE` | `GlobalPLSIAdapter`, including both directions of actual zero coverage |
| [PLSIAHVRPNTExhaustion.lean][exhaustion] | `AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE` | Actual Hadamard `ResolventDecomposition` at a positive regular anchor |
| Same | `AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI` | Actual family reconstruction, weighted readout, two specified limits, and the exhaustion inequality |
| [PLSIAxiomaticMaster.lean][master] | `PLSI_GLOBAL_CAYLEY_QQRH_EQUIVALENCE_ATLAS` | Actual PLSI adapter for the designated family and its identity package |
| [AHVRPNTSharpCutoffClosure.lean][sharp] | `AHVRPNT_CHARACTER_TO_PLSI_CONSERVATION` | `SharpReconstruction χ` and all five fields of `CharacterSharpCutoffProviders χ` |
| Same | `AHVRPNT_SHARP_CUTOFF_TO_GRH` | Those providers for every primitive character, plus `AHVRPNT_UNCONDITIONAL` |

The resolvent defect is the independently defined quantity

\[
\Re\frac{F'(B)}{F(B)}-
\int\frac{B}{B^2+t^2}\,d\nu_{\rm critical}(t).
\]

`ResolventDecomposition` identifies it with a nonnegative off-axis
divisor integral. Its vanishing is then equivalent to the critical-line
condition. The exact weighted arithmetic readout identifies an arithmetic
limit with the critical resolvent. The remaining exhaustion inequality
is not already a consequence of that identification.

For the sharp character route, `SharpReconstruction χ` is convergence for
each fixed compact test function. Its five additional provider fields are
`duality`, `movingAbel`, `fixedTail`, `harmonicLift`, and `normalization`.
The source does not upgrade fixed-test convergence to uniform estimates
for a growing family of interpolation tests, characters, or phases.

The arithmetic finite-sum receiver in
[GrandRHArithmeticSkeleton.lean][skeleton] is also relevant:

```lean
GRAND_RH_iff_finiteArithmeticBound
  (A : AutomorphicData) (E : EquivalenceConditions A) :
  GRAND_RH A ↔ FiniteArithmeticBound A
```

Here `FiniteArithmeticBound` is subexponential growth of the literal
finite prime–Laguerre statistic. `EquivalenceConditions` retains zero
reflection, an exponential truncation tail, an actual-zero Taylor
obstruction, and the reverse zero-free Taylor bound. The fixed source
normalization is center $3$, Laguerre argument $5\log n$, external
factor $5$, and cutoff $\lfloor e^{4k}\rfloor$. The exact
[AHVRPNTHVRDirichletLaguerreBridge.lean][laguerre] preserves these
normalizations when identifying Dirichlet windows.

None of these signatures supplies reduced Euler–Hankel denominators,
integer common divisors of their pencil coefficients, or a bound for
growing interpolation coefficients. An identity expressing an Euler root
as a finite linear combination of prime–Laguerre windows still needs
control of that linear combination and its arithmetic content.

### Selected endpoint inhabitants retain their admitted status

[ATierableAxiomEndpoints.lean][admitted] explicitly declares
`axiom qqrhEndpoint : QQRHEndpoint`, as well as HVR, principal AHVR,
principal AHVRPNT, and Dedekind endpoint axioms. `QQRHEndpoint` abbreviates
`QQRHIdentification`, whose fields already include all-slope QQRH.

[AHVRPNTSharpCutoffClosure.lean][sharp] explicitly declares
`axiom ahvrpntUnconditional : AHVRPNT_UNCONDITIONAL`. The forwarding
[OddZetaConditional/Donors/SharpAHVRPNT.lean][sharp-donor] preserves and
documents that status. [SoftATierExactPLSIMasterClosure.lean][soft-master]
additionally declares `axiom exactMasterBridgePackage` and uses registered
closure inputs. These selected inhabitants cannot be presented as
independent proofs of the estimates or correspondences that they admit.

## 5. The arithmetic content that the analytic donor must control

Let $L$ be the rational Euler matrix of dimension $n\ge1$, and choose
an integer $D>0$ such that $M=DL$ is integral. Put

\[
u=(1,\ldots,1)^T,\qquad \tau=u^T\operatorname{adj}(M)u.
\]

The rank-one determinant identity gives exactly

\[
D^n\det(Xuu^T-L)
=(-1)^{n-1}\bigl(D\tau X-\det M\bigr).
\]

For the nondegenerate canonical pencil $D\tau\ne0$, the reduced root
denominator is therefore

\[
\boxed{q=\frac{|D\tau|}{\gcd(|D\tau|,|\det M|)}.}
\]

This is a determinant and bordered-minor content problem. For nonzero
integer entries the common divisor has prime valuations

\[
v_p(g)=\min\{v_p(D\tau),v_p(\det M)\};
\]

the usual $v_p(0)=+\infty$ convention covers a zero determinant. Merely
bounding the clearing factor or the sizes of these determinants does not
give a lower bound for their common divisor. Rescaling $D$ multiplies
both pencil coefficients and their gcd by the same $n$-th power, so it
cannot create reduced-denominator improvement.

For adjacent integral pencils, normalize the slopes to be positive and
write $A_iX-B_i$, with

\[
g_i=\gcd(A_i,|B_i|),\qquad
C=A_0B_1-B_0A_1>0.
\]

There is no primitive-normalization assumption on the chosen pencils.
Direct cancellation yields

\[
\boxed{\gamma=\frac{C}{A_0g_1},\qquad
d=\frac{C}{A_0g_1+C}.}
\]

Thus a budget certificate is exactly $BC<A_0g_1$. Equivalently, for
$0<\varepsilon<1$,

\[
d\le\varepsilon
\iff
\boxed{\frac{A_0g_1}{C}\ge\frac{1-\varepsilon}{\varepsilon}.}
\]

These are identities for the actual rational pencils, not a conjectured
comparison. What remains conjectural is a lower bound for the displayed
primitive ratio coming from an independently specified analytic donor.

## 6. OPEN finite Riesz-to-content bridge

Fix an actual completion, admissible regular arithmetic anchor, and the
literal Riesz realization in
[UNIVERSAL_RIESZ_BERNSTEIN_CAYLEY_EQUIVALENCE.md][riesz]. Its same-row
cutoff is $X_N=\lceil e^{4N}\rceil$, and its finite cells and defect are

\[
\mathcal B_{N,j}^{(X_N)}
=\binom Nj\sum_{r=0}^{N-j}(-1)^r\binom{N-j}r\,u_{j+r}^{(X_N)},
\]

\[
E_N=\sum_{j=0}^N\left(|\mathcal B_{N,j}^{(X_N)}|
-\Re\mathcal B_{N,j}^{(X_N)}\right),\qquad
e_N=\frac{E_N}{1+E_N}.
\]

Under the note's actual entire-function, completion, zero-correspondence,
Euler-product, and truncation hypotheses, its on-paper derivation gives

\[
\mathrm{RH}_\Lambda\iff\liminf E_N=0\iff e_N\to0.
\]

Under RH, $E_N\le2C_\Lambda(5e^{-4})^N$. The approximate rows need not be
monotone; they are exponentially close to a nonnegative nondecreasing
exact defect. The complex, finite-mass adapter to the real/probability
Lean Hausdorff construction is explicitly still an adapter obligation in
that source note. This finite analytic donor should not be labeled an
already compiled native Riesz theorem.

For the literal odd-zeta sections, define the finite rational minimum

\[
a_s(N)=\min_{J+n\le N,\ J\ge0,\ n\ge1}d_{s,J,n},\qquad N\ge1.
\]

The following is a concrete quantitative research proposal:

\[
\tag{OPEN Bridge}
\boxed{
a_s(N)\le A_s\left(e_N+\frac1{N+1}\right)
\quad(N\ge N_s),\qquad A_s\in\mathbb N_{\ge1}.
}
\]

The actual completion, anchor, cutoff, depth convention, and tolerance
are fixed before seeking this estimate. Constants may depend on $s$.
This is stronger than qualitative admission, and its rate is not justified
by the current identities.

Writing $\varepsilon_N=A_s(e_N+1/(N+1))$, whenever $\varepsilon_N<1$
the proposal is exactly the assertion that some section of depth at most
$N$ satisfies

\[
\boxed{
\gcd(A_1,|B_1|)
\ge\frac{1-\varepsilon_N}{\varepsilon_N}\frac{C}{A_0}.
}
\]

This is the promised finite analytic-to-primitive-content bridge. All
pencil quantities are finite integers. The donor data need not be
rational; certified finite evaluation could test specified constants and
onsets, but cannot prove an all-depth inequality.

Under actual all-slope QQRH, exponential donor decay would make

\[
a_s(N)=O_s(1/N).
\]

Taking $a_s(N)<1/(B+1)$ supplies a budget-$B$ certificate with
depth $O_s(B)$, so the bridge for every odd $s\ge3$ would prove

\[
\mathrm{AllSlopeQQRH}_\Lambda
\Longrightarrow\mathrm{CONJECTURE\_ZETA\_ODD}
\Longrightarrow\forall k\ge1,\ \zeta(2k+1)\notin\mathbb Q.
\]

No uniform constant in $s$ is needed for this quantified conclusion.
An exponential tolerance in place of $1/(N+1)$ would demand the much
stronger logarithmic witness depth; no such efficiency is claimed.

A reverse comparison $e_N\le A'_s a_s(N)+\varepsilon'_N$, with a
prespecified vanishing error, would give $U_s\Rightarrow\mathrm{RH}_\Lambda$.
The forward bridge for every odd weight and the reverse bridge at one
benchmark would give a genuine equivalence with the all-odd conjecture.
Both directions are open. Arbitrary reindexings or error sequences chosen
after assuming the desired limit would merely repackage that limit.

## 7. Recommended attachment boundary

Keep the current canonical conjecture unchanged. Attach the exact finite
integer, score, and cofinal-slope equivalences to it. Use the genuine
actual-moment, actual-resolvent, PLSI, and finite-prime receivers with their
full hypotheses visible. Treat the finite Riesz-to-content estimate above
as the additional research target.

The fixed-character sharp AHVRPNT assumption and the existing prime-window
identities supply useful analytic material for that target. They do not
currently control the moving tests, interpolation amplification, quotient
residues, or common prime valuations of the Euler–Hankel minors. Establishing
one of those concrete estimates would add mathematical information;
renaming arithmetic score saturation as canonical QQRH would not.

[uniform-closure]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/OddZetaUniformStructuralClosure.lean
[native]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/NativeEndpoints.lean
[qq-attachment]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/UniformAdjacentQQRHAttachment.lean
[qq-obstruction]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/UniformAdjacentQQRHObstruction.lean
[consequences]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/ConjectureZetaOddConsequences.lean
[spectral-note]: ODD_ZETA_QQRH_SPECTRAL_COMPARISON.md
[actual-moment]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/GrandRHHVRActualMomentReadout.lean
[germ]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/GrandRHHVRGermContinuation.lean
[hausdorff]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/GrandRHHVRHausdorffConstruction.lean
[pl-core]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/PoissonLelongCore.lean
[pl-top]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/PoissonLelongTopLevel.lean
[exhaustion]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/PLSIAHVRPNTExhaustion.lean
[master]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/PLSIAxiomaticMaster.lean
[sharp]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean
[sharp-donor]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/attack-on-zeta/OddZetaConditional/Donors/SharpAHVRPNT.lean
[skeleton]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/GrandRHArithmeticSkeleton.lean
[laguerre]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/AHVRPNTHVRDirichletLaguerreBridge.lean
[admitted]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/ATierableAxiomEndpoints.lean
[soft-master]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/LanglandsAssembly/SoftATierExactPLSIMasterClosure.lean
[riesz]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/langlands-assembly/UNIVERSAL_RIESZ_BERNSTEIN_CAYLEY_EQUIVALENCE.md
