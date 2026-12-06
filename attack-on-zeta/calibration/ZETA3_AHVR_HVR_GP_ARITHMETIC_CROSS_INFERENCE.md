# Zeta(3): AHVR, HVR, and Gram interfaces at the arithmetic frontier

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## 1. Scope and source identity

This is a read-only source audit and two new paper deductions. It makes no
new Lean, native-work, axiom-audit, or irrationality claim. Existing notes
and accepted sources are unchanged.

The main repository was inspected at
`1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf`. HVR main was resolved once to
`29249c8ff158e97b20475320323206a29626e3b5`. AHVRPNT's default source ref
`semi_native_GRH` was resolved once to
`b6290a8cedb69f9bb6aa27a824e7b10eca322d89`; that ref exposes a ZIP archive,
whose contents were not audited in this task. The historical AHVRPNT text
explicitly cited by the main repository was read at
`03d04eadf1a3f54943ee2020a54492f552deaab7`.

The findings concern the exact inspected interfaces below. They do not
assert that every file in every repository has been audited. No separate
theorem is inferred merely from the label GP; the Gram statements used
here are the explicit source declarations described below.

The new mathematical deductions are:

- An exact finite von Mangoldt and Laguerre-window readout for the actual
  harmonic determinant roots and their anchored combination.
- A quantitative obstruction to representing their unreduced cleared
  positive errors by a fixed HVR packet at negligible amplification.

Neither deduction supplies the missing integer content or selected
residue theorem.

## 2. What the inspected endpoints actually supply

### AHVR and AHVRPNT

The historical theorem
`AHVR.zeroCountingMeasure_from_primePowers` explicitly takes
`hAHVR : ArithmeticHilbertVectorResolvent`, a nonzero conductor, a
primitive character, and a compactly supported test function. Its
conclusion is convergence of a prime statistic to the actual
critical-line zero statistic. [S1]

The historical quantitative interface is

\[
\texttt{RawCharacterEstimate}(\chi):
\quad\exists L,C\ge0\ \forall t>1,
\quad |\psi_\chi(t)-\text{principal term}|
\le C(L+\log t)^2\sqrt t.
\]

Both constants may depend on the character. The subsequent
`BoundaryPrimeEstimate` is uniform on each fixed compact height set,
with a constant depending on the character and the compact set. Its
error is a constant times
`primeTailRate 5 X`, namely
\((\log X)^{5/2}\exp(-\sqrt{\log X})\). The weighted estimate also
includes the test function's L1 norm. This is not a bound uniform in an
arbitrary changing conductor or test. [S1, S2]

In the current odd-zeta donor, `AHVRPNT_UNCONDITIONAL` is a proposition
defined by the characterwise sharp-reconstruction statement. The next
declaration is literally

```lean
axiom ahvrpntUnconditional : AHVRPNT_UNCONDITIONAL
```

The file explicitly labels this a standing admitted hypothesis. The
larger sharp-cutoff module additionally requires such providers as
`LocalDualityProvider`, `MovingAbelControl`, `FixedAbscissaTailControl`,
and `HarmonicAnalyticLift` for its GRH transfer. The name
`AHVRPNT_UNCONDITIONAL` is not proof evidence. [S3, S4]

### HVR

The actual HVR repository states and exposes conditional endpoints
`H00 -> RiemannHypothesis`; its common `H00` input remains unproved.
The inspected measure route constructs a probability measure from the
positive Bernstein rows supplied by H00. It does not construct H00
itself. [S5]

The current assembly's exact packet interface is

```text
AutomorphicHVRPacketCellReadout A:
  packet       : A.Datum -> (Nat -> Nat -> Complex)
  packetSubexp : for each fixed datum D,
                 for every epsilon>0, exists C_(D,epsilon)>0,
                 V_D(d) <= C_(D,epsilon) exp(epsilon*d)
  cell_eq      : packet D k 0 = finitePrimeLaguerre A D k
```

The source proves the resulting subexponential growth after this
readout is supplied. The constant is selected after the datum; it is
not a conductor-uniform estimate for a diagonal family of new data. [S6]

The positive-measure alternative requires the exact datumwise identity

```text
finitePrimeLaguerre A D k = (endpoint D).actualNormalizedMoment k.
```

Because its probability measure is supported on [0,1], the normalized
moment lies in [0,1]. The corresponding source theorem factors the
growth conclusion through the scalar unit-disk bound. The cross-family
moment identity or domination is an input, not a constructed inhabitant.
None of these types contains a reduced rational denominator or a gcd. [S7]

There is a useful exact simplification already proved in the source:

```text
hvrTransfer_iff_positiveToeplitz
automorphicHVRTransfer_iff_weightedL2
```

These use the registered Bernstein contract's field
`variation_one : forall N, actualVariation N = 1`. They show that this
particular transfer condition has exactly the ordinary Toeplitz or
weighted-L2 content; it is not an additional arithmetic bound. [S8]

### Explicit Gram and selected-phase endpoints

The Satake Gram source proves nonnegativity of a rank-one quadratic form
and identifies its trace with a sum of radial-defect squares. Its global
reverse implication requires `SatakeGramEnergyCompleteness`, whose
`detect` field says that an off-critical zero produces strictly positive
selected local Gram energy. The prime-window version likewise requires
an actual positive reduction and a vanishing remainder. These providers
are explicitly not instantiated in those modules. Their target concerns
zeros of L-functions, not rational denominators of zeta approximants. [S9]

For the odd-zeta phase receiver, `CircleRealization`, `JensenInput`, and
`HVRMixedPacket` have their own exact readout and growth fields. In
`SoftAxioms.lean`, phase, circle, and Jensen providers are explicitly
assumed; the mixed-packet growth remains an input. An exceptional-phase
mean-square average does not select the deterministic determinant phase.
The exact missing selected-direction condition is visible in the
exceptional-phase source, rather than supplied by positivity. [S10]

## 3. A concrete exact transfer: the actual harmonic readout is a finite prime-power functional

Let N>=1 and let b_0,...,b_N be any rational coefficients. Put

\[
R=\sum_{i=0}^N b_i H_i^{(3)},\qquad
\tau_\ell=\sum_{i=\ell}^N b_i\quad(1\le\ell\le N).
\]

For integers d with 2<=d<=N define

\[
W_N(d)=\sum_{a=1}^{\lfloor N/d\rfloor}
\frac{\tau_{da}}{a^3\log(da)}.
\]

### Theorem 3.1: exact von Mangoldt readout

\[
\boxed{
R=\tau_1+\sum_{d=2}^N\frac{\Lambda(d)}{d^3}W_N(d).
}
\tag{3.1}
\]

**Proof.** Reverse the finite harmonic sum to obtain
\(R=\sum_{\ell=1}^N\tau_\ell/\ell^3\). For every integer
\(\ell\ge2\), prime factorization gives

\[
\sum_{d\mid\ell}\Lambda(d)=\log\ell:
\]

if \(\ell=\prod p^{a_p}\), only the divisors p,...,p^(a_p) contribute,
with total \(\sum a_p\log p\). Insert this identity into each term
with ell>=2, write ell=da, and exchange the two finite sums. The ell=1
term is precisely tau_1. QED.

For the original r_n, take b_i to be the actual normalized reciprocal-cube
annihilator coefficients. For the anchored T_n, take N=4n and sum the
three actual normalized coefficient vectors of orders n,2n,4n, padded
with zeros, with the fixed raw anchored weights. The exact harmonic
readouts already give R=r_n or R=T_n respectively. Thus (3.1) preserves
the actual sequence; it introduces no alternate approximants.

### Corollary 3.2: exact finite Laguerre-window representation

For N>=2, the nodes 5 log d, d=2,...,N, are distinct. Interpolation gives
a real polynomial P_N of degree at most N-2 with

\[
P_N(5\log d)=W_N(d)\quad(2\le d\le N).
\]

The literal source polynomial `laguerreOne j` is

\[
L_j^{(1)}(t)=\sum_{a=0}^j
\frac{(-1)^a}{a!}\binom{j+1}{a+1}t^a.
\]

Its leading coefficient is (-1)^j/j!, so these polynomials form a
triangular basis. Consequently unique real coefficients lambda_j give

\[
\boxed{
R-\tau_1
=\sum_{j=0}^{N-2}\lambda_j
  \sum_{d=2}^N\frac{\Lambda(d)}{d^3}
                   L_j^{(1)}(5\log d).
}
\tag{3.2}
\]

The inner sum is exactly the principal-conductor specialization of
`dirichletLaguerreWindow`, whose term-by-term identity with the
automorphic prime coefficients is proved by
`primeLaguerreWindow_eq_dirichlet`. The source also proves

```text
finitePrimeLaguerre A D j
 = poleTaylorCoefficient A D j
     - 5 * dirichletLaguerreWindow chi j (primeCutoff j)
```

under its explicit `DirichletLaguerreSpecialization`. [S11]

This is a genuine exact readout, but only a real change of finite basis.
Its limitations are concrete:

- The interpolation coefficients contain logarithms and come with no
  rational-height or integer-lattice bound.
- Their total amplification is not bounded by the interpolation theorem.
- The HVR cell controls the diagonal cutoff
  `primeCutoff j = floor(exp(4*j))`, whereas (3.2) has a common cutoff N.
  Identifying these requires additional tail or packet readout control.
- The determinant-specific information is now in the signed weights
  W_N and lambda_j. Characterwise convergence does not bound those
  varying weights or force their integer tail sums to have large gcd.

In particular, this derivation does not assume that interpolation
preserves the growth or arithmetic properties of the donor basis.

## 4. A quantitative obstruction to an inexpensive HVR readout of the unreduced forms

Write x=zeta(3), and retain the actual anchored bound

\[
\frac1{540n^5}<x-T_n<\frac{600}{n^5}.
\tag{4.1}
\]

Choose positive integer S_j clearing the coefficients of the normalized
annihilator p_j. Then ell_j^3 S_j r_j is integral, where
ell_j=lcm(1,...,j). Let C>=1 be a fixed integer clearing the three raw
weights of T. The explicit positive integer

\[
D_n=C\ell_{4n}^3 S_nS_{2n}S_{4n}
\tag{4.2}
\]

clears T_n. At every good prime p, the paper dilation theorem gives
p not dividing den(T_p), while p^3 divides D_p. Therefore

\[
\delta_p=D_p/p^3\in\mathbb Z_{>0},\qquad
A_p=\delta_p T_p\in\mathbb Z.
\]

The elementary bound ell_(4p)>=2^(4p-1), together with (4.1), gives

\[
\boxed{
J_p:=\delta_p(x-T_p)
>\frac{2^{12p-3}}{540p^8}.
}
\tag{4.3}
\]

This proof uses only S_j,C>=1; it holds for every permitted choice of
these coefficient clearers. The elementary lcm proof is given in
[ZETA3_EULER_ARITHMETIC_NORMAL_FORM.md](ZETA3_EULER_ARITHMETIC_NORMAL_FORM.md).

### Theorem 4.1: HVR amplification cost

Suppose one fixed nonnegative packet variation satisfies

\[
\forall\varepsilon>0\ \exists C_\varepsilon>0\ \forall d,
\quad V(d)\le C_\varepsilon e^{\varepsilon d}.
\]

Suppose, along the good primes, d_p<=Kp for a fixed K>=0 and

\[
J_p\le B_p V(d_p).
\]

Then B_p is positive and

\[
\boxed{\liminf_{p\to\infty}\frac{\log B_p}{p}
\ge12\log2.}
\tag{4.4}
\]

**Proof.** For every epsilon>0, (4.3) implies

\[
\frac{\log B_p}{p}
>12\log2-\varepsilon K
-\frac{3\log2+\log540+8\log p+\log C_\varepsilon}{p}.
\]

Take liminf along the good primes, then let epsilon decrease to zero.
QED.

For a normalized positive-HVR moment, the stronger bound V<=1 gives
the explicit B_p>=J_p directly. Thus neither a unit moment nor a fixed
subexponential packet can absorb this unreduced positive form at bounded
or subexponential amplification and linear depth.

### Corollary 4.2: the missing integer content cannot be hidden in normalization

Define the actual content

\[
g_p=\gcd(|A_p|,\delta_p),\qquad
q_p=\operatorname{den}(T_p)=\delta_p/g_p.
\]

Then the fully reduced form is exactly

\[
q_p(x-T_p)=J_p/g_p.
\tag{4.5}
\]

If an exact HVR readout or domination yields

\[
J_p/g_p\le B_pV(d_p),\qquad d_p\le Kp,
\qquad \log B_p=o(p),
\]

the same argument forces

\[
\boxed{\liminf_{p\to\infty}\frac{\log g_p}{p}
\ge12\log2.}
\tag{4.6}
\]

This is a necessary content cost for that proposed transfer, not a proof
that the actual g_p attains it. Even boundedness or subexponential growth
of the reduced form is weaker than its convergence to zero. A completed
small-integer-form argument needs both the actual content/lattice
identification and enough decay after normalization.

The obstruction concerns the specified unreduced clearing and the stated
packet depth/amplification. It is not a lower bound for the fully reduced
denominator, and does not exclude other approximants or arithmetic
normalizations justified by a new theorem.

## 5. Resulting cross-inference boundary

There is now an exact finite bridge from the actual determinant
coefficients to the donor's prime-power windows. The inspected HVR,
AHVRPNT, and Gram results do not supply the quantitative arithmetic
properties required to carry that bridge through to small integer forms.

The missing object is identifiable: an estimate for the actual integer
content g_p, a controlled lattice-preserving normalization, or a theorem
that the selected rational intervals/residues escape the forbidden
lattice cells. A scalar probability-moment bound, characterwise limit,
or positive quadratic representation has none of these properties in
its inspected type.

Making the prime cutoff arbitrarily large can improve approximation to
a supplied analytic observable. It does not by itself separate that
observable from a rational lattice point. Similarly, substituting a new
datum at every conductor does not inherit the fixed-datum HVR constant.

These are precise missing transfers, not new assumptions silently added
to the endpoint packages. No independent zeta(3) closure follows from
this cross-inference batch.

## Sources inspected

- **S1:** [Historical AHVRPNT theorem](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPNT.lean) and [raw character estimate](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeBoundary.lean).
- **S2:** [BoundaryPrimeEstimate and weighted transfer](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeReconstruction.lean).
- **S3:** [Literal standing sharp donor](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Donors/SharpAHVRPNT.lean).
- **S4:** [Sharp-cutoff closure and its providers](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean).
- **S5:** [HVR conditional endpoint scope](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/README.md), [Hausdorff measure from positive rows](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/HausdorffMeasure.lean), and [actual measure-resolvent endpoint](https://github.com/randogelist/Hilber-Vector-Resolvent-Theory/blob/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean).
- **S6:** [Datumwise packet and exact cell readout](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/GrandRHHVRPacketCellReadout.lean).
- **S7:** [Positive-moment lift](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/GrandRHHVRPositiveMomentLift.lean), [scalar normalization](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/GrandRHHVRPositiveMomentNormalization.lean), and [weighted domination](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/GrandRHHVRWeightedMomentDomination.lean).
- **S8:** [HVR transfer collapse to Toeplitz/weighted L2](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/GrandRHHVRTransferCollapse.lean).
- **S9:** [Satake Gram energy](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/SoftATierExactPLSISatakeGramEnergy.lean) and [prime-window positive reduction](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/SoftATierAHVRPNTPrimeWindowSatakeGramReduction.lean).
- **S10:** [Odd-zeta conditional receiver](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional.lean), [visible soft assumptions](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/SoftAxioms.lean), and [exceptional selected phase](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta-odd/GRH-Exceptional-Phase-B-Tier.txt).
- **S11:** [Exact Dirichlet prime-Laguerre bridge](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/AHVRPNTHVRDirichletLaguerreBridge.lean) and [literal Laguerre polynomial, cutoff, and arithmetic definitions](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/langlands-assembly/LanglandsAssembly/GrandRHArithmeticSkeleton.lean).
