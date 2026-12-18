# PACKAGE_FREEZE — S01–S08

**Freeze state:** FROZEN.
**Target:** FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER.
**Classification:** A-Tierable-potential; not AX, BX, A-Tierability-ready, or proof evidence.
**Frozen items:** stage names, module responsibilities, public endpoint names, mathematical normalizations, dependency order and scope limits.

A later change to an S01–S08 interface, endpoint statement, or dependency edge requires an explicit revision to this freeze document. Proof improvements within the frozen interfaces do not change the package identity.

## S01 — FDSP₂ arithmetic

**Directory:** Spine/S01_FDSP2_Arithmetic/

Modules:
- WeightFunction.lean — define the exact code-dependent weight Ac.
- CharacterTwists.lean — characterwise twist interface.
- MixedJets.lean — mixed s,t derivatives of the FDSP₂ transform.
- Specialization.lean — concrete evaluation at residual s=0,t=1.
- CoefficientExpansion.lean — affine FRONTDOOR digit formula.

Frozen coordinate:
\[
V_{\chi,k,m,q}(c)=B_{\chi,k,m,q}
+\sum_{j\geq0}\frac{c(j)}{\operatorname{denom}(b,j+1)}
(j+1)_{\underline q}L^{(m)}(2k+2j+3,\chi),
\]
where
\[
B_{\chi,k,m,q}=
\begin{cases}
L^{(m)}(2k+1,\chi),&q=0,\\
0,&q>0.
\end{cases}
\]
Here (j+1)_{\underline q} is the falling factorial. The q-derivative chain factor is included exactly; the resulting Dirichlet exponent is 2k+2j+3, independent of q.

**Endpoint:** FDSP2_MIXED_JET_COORDINATE.

## S02 — GP arithmetic measure

**Directory:** Spine/S02_GP_Measure/

Modules:
- PositiveMeasure.lean — scalar q-derived positive measures.
- CharacterLogarithmicMoments.lean — character and logarithmic moment functions on the discrete support.
- DerivedMeasureMoments.lean — exact FDSP₂/GP moment identity.
- MeasureRecovery.lean — code recovery from the q=0 Hausdorff moment sequence.

Frozen measure:
\[
\mu_{c,q}=\sum_{n\geq1}A_c^{(q)}(n^{-2})n^{-(2q+3)}\delta_{n^{-2}}.
\]
For admissible nonnegative code coefficients, Ac^(q)(t)≥0 on [0,1], so μc,q is positive. Its total mass is finite by the coefficient bounds and the n^{-(2q+3)} factor.

Frozen identity:
\[
V_{\chi,k,m,q}(c)
=\int \chi(n)(-\log n)^m t^{k-1}\,d\mu_{c,q}(t).
\]
The integrand is a support function on t=n^{-2}; no noninteger n is intended.

**Endpoint:** FDSP2_GP_DERIVED_MEASURE_MOMENTS.

## S03 — HVR resolvent

**Directory:** Spine/S03_HVR_Resolvent/

Modules:
- MatrixMeasure.lean — finite-channel positive matrix-valued measures.
- ScalarResolvent.lean — scalar Stieltjes/Herglotz resolvent.
- MatrixResolvent.lean — matrix Herglotz transform and positivity.
- TaylorMoments.lean — Taylor coefficients at reciprocal infinity.
- ResolventRecovery.lean — moment recovery and measure uniqueness.

For a finite channel set Λ⊂{(χ,m)}, define
\[
v_n=((\chi(n)(-\log n)^m))_{(\chi,m)\in\Lambda}
\]
and
\[
M_{c,q,\Lambda}
=\sum_{n\geq1}w_{c,q}(n)v_nv_n^*\delta_{n^{-2}},
\quad
w_{c,q}(n)=A_c^{(q)}(n^{-2})n^{-(2q+3)}.
\]
For every Borel set E, Mc,q,Λ(E) is positive semidefinite.

Define
\[
G_{c,q,\Lambda}(z)=\int_{[0,1]}\frac{dM_{c,q,\Lambda}(t)}{t-z},
\qquad
J_{c,q,\Lambda}(w)=-\frac{G_{c,q,\Lambda}(1/w)}{w}.
\]
Then
\[
J_{c,q,\Lambda}(w)=\sum_{r\geq0}A_r(c,q,\Lambda)w^r,
\qquad
J^{(r)}(0)=r!A_r.
\]
The principal column indexed by the base channel (1,0) recovers the S02 moments and hence the S01 coordinate.

**Endpoint:** FDSP2_GP_MATRIX_HVR_RESOLVENT.

## S04 — Common intertwiner

**Directory:** Spine/S04_Common_Intertwiner/

Modules:
- CoordinateIdentity.lean — S01 specialization equals S02 moment.
- DerivedMomentIdentity.lean — all q-derived measures.
- ResolventIdentity.lean — S02 moment equals S03 matrix-resolvent Taylor coefficient.
- NormalizationProof.lean — shifts, factorials, character channels and signs.
- Intertwiner.lean — public assembly.

Frozen identity:
\[
V_{\chi,k,m,q}(c)
=
\frac{[J_{c,q,\Lambda}^{(k-1)}(0)]_{(\chi,m),(1,0)}}{(k-1)!},
\]
whenever Λ contains (χ,m) and (1,0).

**Critical boundary:** S03's code-dependent GP/HVR resolvent and S05's auxiliary coefficient-generating resolvent are distinct objects. S04 does not assert that they are equal. Their compatibility is through the common coefficient/moment identities and their separate roles in the same tail-rank proof.

**Endpoint:** FDSP2_GP_HVR_MOMENT_INTERTWINER.

## S05 — Pole filtration

**Directory:** Spine/S05_Pole_Filtration/

Modules:
- CoefficientGeneratingFunction.lean — auxiliary coefficient resolvent.
- EulerOperator.lean — θ=z∂z and Pq(θ).
- LocalPrincipalPart.lean — local extraction at each square pole.
- PoleOrder.lean — exact order q+1.
- TailRelationContinuation.lean — analytic continuation of a tail-zero generating series.

For fixed (χ,k,m),
\[
H_{\chi,k,m}(z)=
\sum_{j\geq0}L^{(m)}(2k+2j+3,\chi)z^j
=\sum_{n\geq1}
\frac{\chi(n)(-\log n)^m n^{-(2k+3)}}{1-z/n^2}
\]
on |z|<1, with a meromorphic continuation away from z=n².

Let
\[
\theta=z\partial_z,\qquad
P_q(X)=\prod_{r=0}^{q-1}(X+1-r).
\]
Then the coefficient of z^j in Pq(θ)Hχ,k,m is
\[
(j+1)_{\underline q}L^{(m)}(2k+2j+3,\chi).
\]
At z=N², the local principal-part extraction is
\[
\lim_{z\to N^2}(1-z/N^2)^{q+1}P_q(\theta)H_{\chi,k,m}(z)
=q!\chi(N)(-\log N)^mN^{-(2k+3)}.
\]
The local proof splits off the N-th summand and proves normal convergence of the remaining series near N². The identity theorem transports a tail-zero power-series relation to the connected pole complement.

**Endpoint:** FDSP2_COEFFICIENT_RESOLVENT_POLE_FILTRATION.

## S06 — Tail rank

**Directory:** Spine/S06_Tail_Rank/

Modules:
- OrdinaryPrimeRowDonor.lean — restrict FDSP₂ prime_rows_independent to ordinary rows.
- LargestPoleDescent.lean — descend through the maximal q pole order.
- TailCoefficientIndependence.lean — independence on every tail.
- DigitBlockBasis.lean — arbitrarily late invertible normalized digit blocks.

For each fixed q, the map
\[
(\chi,k,m)\mapsto\operatorname{Ordinary}(\chi,2k+3,m)
\]
is injective. After S05 isolates the maximal q layer, the ordinary-row restriction of the existing FDSP₂ prime-row theorem forces its finite relation coefficients to vanish. Descending in q proves full finite tail independence.

The exponential-polynomial least-index proof is retained as an independent paper derivation/fallback, but it is not the frozen primary S05–S06 dependency route.

**Endpoint:** CS08_TAIL_RANK.

## S07 — Royal Court

**Directory:** Spine/S07_Royal_Court/

Modules:
- EnhancedIndex.lean — (χ,k,m,q).
- EnhancedReadout.lean — the S01 coordinate transported through the FRONTDOOR code/readout homeomorphism.
- BinaryUnisolvence.lean — finite-difference polynomial unisolvence using only binary digit choices.
- MultiblockNowhereDense.lean — closed nowhere-dense polynomial relations on finite products of the full carrier.
- RelationScheduler.lean — countable finite-polynomial schedule over the enhanced index.
- PerfectFusion.lean — reuse the generic CS04 countable-fusion core.
- FiniteSupportRecovery.lean — generic polynomial renaming and algebraic-independence recovery.

The frozen theorem is for the **full carrier** H(b,σ), b≥2, 0≤σ≤1. It does not claim the same conclusion inside every arbitrary uncountable analytic subset of H(b,σ).

**Endpoint:** ROYAL_COURT_ENHANCED_INDEPENDENCE.

## S08 — Conditional closure

**Directory:** Spine/S08_Conditional_Closure/

Modules:
- BridgeAssembly.lean — exact imports and dependency assembly.
- MainTheorem.lean — public full-carrier theorem.
- AssumptionLedger.lean — explicit parent and bridge assumptions until their proof terms are available.
- EvidenceBoundary.lean — scope and non-claims.

The public theorem target is:
\[
\forall b\geq2,\ \forall\sigma\in[0,1],\ \forall K\subseteq\mathbb C
\text{ countable subfield},\
\exists P\subseteq H(b,\sigma)
\]
such that P is compact, perfect, |P|=c, and
\[
\operatorname{AlgInd}_K
\{V_{\chi,k,m,q}(x):x\in P,\ \chi\text{ primitive},\ k\geq1,\ m,q\geq0\}.
\]
This is numerical mixed-jet algebraic independence. It is not differential-algebraic independence of analytic germs over C(s,t).

**Endpoint:** FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER.

## Explicitly outside the freeze

- S00 shared foundations.
- Differential-field / differential-algebraic transfer.
- The stronger arbitrary uncountable analytic-subset Royal Court theorem.
- P-admission and OZDI.
- Classical Schanuel.
- Equality of the code-dependent GP/HVR resolvent with the auxiliary coefficient-generating resolvent.
- Any promotion of existing CS01–CS07, FDSP₂, or historical worker evidence.

No sorry, sorryAx, unapproved axiom, or skipped kernel check is permitted in eventual A-Tier source.