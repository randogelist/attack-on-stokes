# A conjectural closure chain through actual GP and spectral interfaces

Branch: main  
Target: B-Tier  
Work baseline: 53305836bc92a68b2f8bb0c1341a8a2545462ce8  
Status: static source preparation and mathematical derivation.

The useful chain has exact middle edges and named, quantitative open
bridges at its ends. The native GGH and MMSM endpoints are separate
statements about actual trajectories, traces, and measures. They enter
only after their data and their quantitative comparison are supplied.

The new source is
[ConjecturalClosureSpectral.lean](../OddZetaConditional/ConjecturalClosureSpectral.lean).
It imports the prepared ConjecturalClosureCore and existing package
dependencies. It adds no axiom, omitted proof, Spine dependency, or
native PDE model.

## 1. The precise goal and the chain

Let G be the actual desired conclusion

\[
G:\quad\forall k\ge1,\qquad \zeta(2k+1)\notin\mathbb Q.
\]

Use the following concrete nodes:

| Node | Definition |
|---|---|
| A | The frozen CONJECTURE_ZETA_ODD for the literal canonical roots |
| B | For every weight and budget, a rational canonical GP correction has score greater than \(B/(B+1)\) |
| C | The defects of the actual canonical one-atom spectral packets have infimum zero, separately at every weight |
| D(P) | A specified donor packet family P has defects with infimum zero, separately at every weight |

The chain is

\[
\boxed{G\ \underset{H_{\rm complete}}{\Longleftrightarrow}\
A\ \Longleftrightarrow\ B\ \Longleftrightarrow\ C\
\underset{T(P)}{\Longleftrightarrow}\ D(P).}
\tag{1}
\]

The middle equivalences need no new research premise. The first
equivalence needs the specific completeness bridge

\[
H_{\rm complete}:\quad
\forall k\ge1,\quad
\operatorname{Irrational}(\zeta(2k+1))
\Longrightarrow
\operatorname{AdjacentAdmission}(\rho_k).
\tag{2}
\]

The direction A implies G is already the actual uniform receiver.
The converse (2) is open. It is not a consequence of positivity,
half contraction, or ordinary rational approximation; the sparse binary
counterexample in the arithmetic research note rules out that generic
argument.

The last equivalence needs the numeric transport T(P) described in
Section 5. Donor vanishing and the transport are separate assumptions.
In particular, this chain does not relabel an arbitrary project
proposition as spectral saturation.

The exact prepared names are:

- Core: AllOddZetaIrrational and IrrationalityToCanonicalAdmission.
- GP: UniformCanonicalGPAdmission.
- Spectral: UniformCanonicalSpectralDefectNull and
  UniformDonorDefectNull P.
- Bridge: CalibratedDefectTransport P.

The file proves the displayed conditional chains by composition. The
new proof source still requires matching native diagnostics.

## 2. Actual finite GP calibration

Fix k, J, n with k at least one. Let

\[
\gamma=q_{k,J+1,n}(\rho_{k,J+1,n}-\rho_{k,J,n})>0,
\qquad \sigma=\frac1{1+\gamma}.
\]

The canonical rank-one construction gives a rational positive definite
matrix Q with normalized minimum gamma. The readout on the Q-Hilbert
space is \(\mathcal L(a)=u^Ta\), where u is the all-ones vector.
For residual one,

\[
\mathcal S(a)=1-(1-u^Ta)^2-a^TQa,\qquad
\max_a\mathcal S(a)=\sigma.
\]

On its normalized minimizing direction \(c\), the actual scalar score is

\[
\mathcal S(tc)=1-(1-t)^2-\gamma t^2.
\]

The already prepared GP attachment proves

\[
\mathcal S(tc)+(1+\gamma)(t-\sigma)^2=\sigma.
\tag{3}
\]

Its optimum occurs at the rational coefficient t equal to sigma.
Therefore

\[
B\gamma<1
\Longleftrightarrow
\sigma>\frac B{B+1}
\Longleftrightarrow
\exists t\in\mathbb Q:\ \mathcal S(tc)>\frac B{B+1}.
\tag{4}
\]

The full finite Hilbert identification is derived in
[CZO_HILBERT_ENDPOINT_RESEARCH](CZO_HILBERT_ENDPOINT_RESEARCH.md).
The actual source endpoints are
[DualGP.packetScore_completion][dualgp],
packetScore_le_normalMass, and packetScore_optimum.
Their normal equation, adjoint, and normal mass have all been identified
for this Q-model. A transport to the actual PDE graph is not part of
that finite calculation.

## 3. A finite spectral packet with computed moment and defect

The new RationalSpectralPacket has a finite index set, rational nodes
\(\lambda_i\in[0,1]\), nonnegative rational weights \(w_i\), and
\(\sum_iw_i=1\). Its quantities are computed from those data:

\[
m(P)=\sum_i\lambda_iw_i,\qquad
d(P)=\sum_i(1-\lambda_i)w_i=1-m(P).
\tag{5}
\]

This is the unit-residual rational core of the actual
[FiniteSpectralMassPacket][spectral] interface. The source also proves
its finite hot-mass calculation: if nodes on a selected hot set are at
least delta and the hot weight is at least theta, then

\[
\delta\theta\le m(P).
\tag{6}
\]

This is the same finite inequality used in the existing project
finiteSpectralMass_floor theorem. It does not assert saturation.

The canonical packet has exactly one node and weight:

\[
\lambda_0=\sigma_{k,J,n},\qquad w_0=1.
\]

Consequently its first moment is the actual canonical GP optimum and
its defect is

\[
d_{k,J,n}=1-\sigma_{k,J,n}
=\frac{\gamma_{k,J,n}}{1+\gamma_{k,J,n}}\in(0,1).
\tag{7}
\]

The exact finite threshold is

\[
\boxed{B\gamma_{k,J,n}<1
\Longleftrightarrow d_{k,J,n}<\frac1{B+1}.}
\tag{8}
\]

The Archimedean step then yields the proved source equivalence

\[
\boxed{A\Longleftrightarrow
\forall k\ge1\ \forall\varepsilon\in\mathbb Q_{>0}\
\exists J,n:\ d_{k,J,n}<\varepsilon.}
\tag{9}
\]

This is cofinal vanishing, not convergence along every path and not a
joint infimum over all weights. The exact Lean name is
CONJECTURE_ZETA_ODD_IFF_UNIFORM_SPECTRAL_DEFECT_NULL.

## 4. Why the actual GGH floor is a weaker endpoint

The actual CandidateOneSpectralTailPremise in SpectralProvider fixes one
positive delta and theta along an actual orbit. Every finite packet is
calibrated to the same actual residual norm and normal mass:

\[
\sum_iw_i=\|r\|^2,\qquad
\sum_i\lambda_iw_i
=\langle r,\mathcal L\mathcal L^*z\rangle,\qquad
\mathcal L\mathcal L^*z+z=r.
\]

It also supplies an actual finite-library correction whose tail is
bounded by \((\delta\theta/2)\|r\|^2\). The source theorem
finiteGram_of_spectralTail returns the positive floor
\(\eta=\delta\theta/2\).

That theorem does not force the normalized moment toward one. A constant
packet with node one-half and weight one has a positive hot floor and
defect one-half forever. It therefore fails (9).

The project's [conditionalPackage_GGHAt][conditional] additionally needs
the actual graph smoothness, the critical-to-safe lift, uniqueness, and
GGHConditionalCoverage. The coverage predicate quantifies over each
actual target datum and contains actual normal-flow or alternative
witnesses. The scalar canonical construction supplies none of those
trajectories or native readout equalities.

An unqualified arrow from native GGH to CZO would therefore require a
new quantitative extraction theorem. An arrow in the reverse direction
would require an actual native admission/coverage theorem. Merely
instantiating the generic packet algebra is neither arrow.

## 5. A signed numeric transport law, with both directions explicit

Fix a specified packet family \(P_{k,i}\). Let \(D_{k,i}=d(P_{k,i})\).
The strict multiplicative transport implemented in the new source is:

\[
\begin{aligned}
T_{\to}:\quad&
\forall k\ge1\ \exists C_k>0\
\forall i\ \exists J,n:
d_{k,J,n}\le C_kD_{k,i},\\
T_{\leftarrow}:\quad&
\forall k\ge1\ \exists C'_k>0\
\forall J,n\ \exists i:
D_{k,i}\le C'_kd_{k,J,n}.
\end{aligned}
\tag{10}
\]

The constants are positive rationals and may depend on the weight.
Each inequality has a definite numerical direction and refers to
computed finite defects. No donor conclusion appears as a field.

The first law and donor defect nullity imply CZO: select a donor defect
below \(\varepsilon/C_k\), then use the first comparison. The second law
and CZO imply donor nullity. Together they prove

\[
\boxed{A\Longleftrightarrow D(P).}
\tag{11}
\]

The native source receiver takes T(P) as an ordinary explicit argument.
It does not declare T(P) as an axiom or provide an inhabitant.

For a substantive finite-output conjecture, the source additionally
defines BudgetedDefectTransport. It takes two prescribed depth maps as
data and adds

\[
J+n+1\le F_k(i)\quad\hbox{in the first direction},\qquad
i\le G_k(J+n+1)\quad\hbox{in the second direction}.
\]

Thus the witness cannot be postponed to an unrestricted index after its
smallness is known. The maps must be fixed from the proposed project
construction. The budgeted transport implies (10), and the source gives
the corresponding goal-to-donor equivalence under completeness.
This stronger statement is the preferable independent research target.

**Finite-zero limitation.** Since every canonical defect is strictly
positive, the first inequality in (10) cannot hold at a donor packet
whose defect is exactly zero. The strict comparison is suitable only
when the chosen donor packets avoid such exact finite saturation.
This is a real restriction, not an automatic property of native data.

For applications that allow exact finite donor zeros, a more flexible
OPEN comparison should include controlled vanishing slack and fixed
depth maps. Define

\[
a_k(N)=\min_{J+n+1\le N}d_{k,J,n},\qquad N\ge1.
\]

Let \(D_k(N)\) be a prescribed nonnegative donor frontier, with its own
cutoff and actual data fixed. A useful pair of comparison laws is

\[
\begin{aligned}
a_k(\phi_k(N))
 &\le C_k\left(D_k(N)+\frac1{N+1}\right),\\
D_k(\psi_k(N))
 &\le C'_k\left(a_k(N)+\frac1{N+1}\right).
\end{aligned}
\tag{12}
\]

Here the depth maps are explicit, at least one, and tend to infinity.
For monotone frontiers, (12) proves equivalence of their zero limits.
The slack accommodates exact finite zero defects. Formula (12) is a
paper target, not a theorem asserted by the prepared source.

The sign in (10) or (12) matters. A lower bound on canonical defect by a
vanishing donor defect does not force canonical defect to vanish.
Similarly, a comparison of unnormalized GP masses is insufficient when
the residual norms or the arithmetic denominator scales differ.

## 6. What a native donor instance must actually supply

To specialize (10) to an actual GGH/GP donor, specify the native context,
target datum, trajectory, cutoff, tangent operator, residual, and normal
equation solution at each donor index. For a nonzero residual the
normalized mass is

\[
m_{\rm native}
=\frac{\langle r,\mathcal L\mathcal L^*z\rangle}{\|r\|^2}.
\tag{13}
\]

The moment represented by the finite donor packet must equal this
quantity, or an explicitly controlled approximation to it. Its nodes
and weights cannot be replaced by the desired canonical score without
proving that calibration.

The new finite packet is rational. The actual Spine packet is real.
An instance with genuinely nonrational native spectral data therefore
also needs a justified rational enclosure or a corresponding real
version of the finite transport. There is no implicit rationality
assumption on native spectra.

After constructing these data, the open mathematical work remains the
specific comparison (10) or (12), including the reduced denominator
inside gamma. This is precisely where a native spectral theorem would
have to give arithmetic information.

For a literal equivalence with a full native GGH endpoint, both the
extraction of these calibrated donor packets from actual GGH witnesses
and reconstruction of actual witness coverage from donor nullity would
be required. The existing conditional assembly supplies an endpoint for
the latter only once its actual coverage and other hypotheses are
present; it does not manufacture them.

## 7. MMSM is a full-mass exact-trace endpoint, not a pointwise packet claim

The current aggregate MMSM source imports its split Frontier module.
In the inspected [Common][mmsm-common] source,

\[
A_\infty=\operatorname{range}(M.\mathrm{trace}),\qquad
\mathrm{FrontierAt}(\mu,M)
=\mathrm{MeasurableSet}(A_\infty)
\ \land\ A_\infty\subseteq\mathrm{Reg}_\infty
\ \land\ \mu(A_\infty)=1.
\]

The actual capstone [MMSM_of_routes][mmsm-frontier] consumes NativeSpine,
measurability, and CoverageRoute for every cell. Its probability measure
is fixed per dimension/domain before viscosity varies. The prescribed
centered full-support Gaussian is still a native law-provider obligation
in the [endpoint register][mmsm-endpoints]; the generic capstone accepts
the supplied probability measure.

The source also proves frontier_null_exceptions. Thus a nonempty null
exceptional set is compatible with the conclusion.

To attach a prescribed zeta-encoded datum \(x_{k,i}\), one must prove
membership in the selected exact-trace image or a suitable robust
selection theorem. Full support of the Gaussian does not turn a
measure-one event into a statement about every prescribed point.
Changing the law to put mass on the desired encoded point would change
the frozen goal.

A more natural measure-level donor uses actual measurable finite
sections \(E_N\) under the same fixed law. If those sections increase to
the selected global trace image, their coverage defects satisfy

\[
D(N)=1-\mu(E_N)\longrightarrow1-\mu(A_\infty).
\tag{14}
\]

Once native soundness and measurability are supplied, zero limit in (14)
is an exact per-cell full-mass criterion. Establishing that the finite
sections exhaust the selected global image, including any finite-to-global
realization gap, is a separate actual provider obligation.

To connect (14) to the odd-zeta chain, one can propose (12) with this
specific D(N). Its reverse direction is indispensable for an equivalence.
Moreover the transport must cover every required dimension, domain, and
positive viscosity if the claimed endpoint is full MMSM. A countable
family of odd weights does not automatically cover all of those cells.

A two-node probability packet can encode a coverage mass, but its
moment is then a measure of an event. This does not identify it with
the normal mass (13). A new numerical calibration between event
coverage and actual GP correction mass is needed to pass through both
native interfaces.

## 8. Evidence and the recommended research boundary

| Edge or assertion | Status |
|---|---|
| CZO implies actual all-odd irrationality | Existing matching native work evidence belongs to the exact previously checked source |
| CZO iff canonical rational GP admission | Existing prepared GP theorem; its source-specific native diagnostics remain separate |
| Canonical GP admission iff canonical spectral defect nullity | Complete proof source prepared in ConjecturalClosureSpectral |
| Goal iff CZO | Conditional on the OPEN IrrationalityToCanonicalAdmission bridge |
| Canonical defect nullity iff donor packet defect nullity | Conditional theorem under the explicit numeric transport (10) |
| Finite-depth comparison with slack (12) | OPEN mathematical target |
| Actual GGH packet calibration and full coverage | Native data and provider obligations; not supplied by the rational model |
| Full MMSM equivalence | Requires actual fixed-law section/exhaustion and two-sided coverage transport for every native cell |

The next substantive bridge should be a concrete inequality in (10) or
(12) for an independently fixed native donor. Adding a bare proposition
equivalence would hide the arithmetic work. The quantity that must be
controlled is still the actual reduced-denominator cost, equivalently
the primitive gcd/minor ratio in the arithmetic research note.

No local Lean/Lake/kernel execution, hashing, publication, submission,
or CI-state reads were performed for this work.

[dualgp]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Spine/M04/DualGP.lean
[spectral]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Spine/M05/SpectralProvider.lean
[conditional]: https://github.com/randogelist/attack-on-stokes/blob/926f9d9a748fa7ed10087f834a2ff391873fc35b/Spine/M07/ConditionalPackage.lean
[mmsm-common]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Common.lean
[mmsm-frontier]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Frontier.lean
[mmsm-endpoints]: https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/endpoints/MMSM_ENDPOINTS.json
