# TPC factorial, native-endpoint, and Fourier closure chain

Classification: B-Tier conditional source development.  
Branch: `main`. Package: `attack-on-tpc`. Assigned native worker: `leaner-e-12`.

This continuation extends the existing TPC trace, HXY, Weil, Hilbert-projection,
and rational-certificate atlas. It adds the selected twin-prime factorial
constant, the exact native project endpoint objects, and the exact PLSI Fourier
frontier. It does not claim an unconditional proof of TPC.

## 1. Consecutive closure chain

The selected chain is

\[
\boxed{
\begin{aligned}
\mathrm{TPC}
&\Longleftrightarrow
\text{all factorial-series truncation residuals are positive}\\
&\Longleftrightarrow
\text{the selected twin-prime factorial value is Liouville}\\
&\Longleftrightarrow
\text{the shifted Hausdorff moment edge reaches }1\\
&\Longleftrightarrow
\text{the registered Bernstein-HVR spectral radius is }1\\
&\Longleftrightarrow
\text{the registered positive-HVR normalized moments reach the edge}\\
&\Longleftrightarrow
\text{the registered principal-AHVR trace reaches the edge}\\
&\Longleftrightarrow
\text{the registered principal-AHVRPNT zero readout reaches the edge,
with fixed-test reconstruction}\\
&\Longleftrightarrow
\text{the registered Fourier-projection closure network}\\
&\Longleftrightarrow
\text{the selected master-family joint certificate}.
\end{aligned}
}
\]

The exact theorem-level atlas is
`REGISTERED_NATIVE_ANALYTIC_EQUIVALENCE_ATLAS`. The corresponding asserted
network is `RegisteredNativeAnalyticClosureNetwork`.

## 2. Exact factorial-series object

The Lean source now defines the literal series

\[
\mathfrak T_!
=
\sum_{n\ge0}
\begin{cases}
2^{-n!},&n,n+2\text{ prime},\\
0,&\text{otherwise},
\end{cases}
\]

its rational truncations

\[
T_N=
\sum_{0\le n\le N}
\begin{cases}
2^{-n!},&n,n+2\text{ prime},\\
0,&\text{otherwise},
\end{cases}
\]

and the residual \(\mathfrak T_!-T_N\). The terms at \(n=0,1\) vanish, so this
is the same selected constant as the sum starting at \(n=2\).

`TwinPrimeFactorialAnalyticModel` contains only three analytical obligations:

1. summability of the selected nonnegative factorial series;
2. residual positivity at threshold \(N\) is equivalent to a twin-prime start
   strictly beyond \(N\);
3. positivity at every threshold is equivalent to the explicit Liouville
   approximation predicate.

The selected axiom is
`AX_TWIN_PRIME_FACTORIAL_ANALYTIC_MODEL`. It contains no inhabitant of TPC and
no assertion that the Liouville condition holds.

## 3. Native endpoint object matching

The project already provides these exact endpoint inhabitants:

- `A_TIERABLE_HVR_BERNSTEIN_ENDPOINT`;
- `A_TIERABLE_HVR_RESOLVENT_ENDPOINT`;
- `A_TIERABLE_PRINCIPAL_AHVR_ENDPOINT`;
- `A_TIERABLE_PRINCIPAL_AHVRPNT_ENDPOINT`.

The TPC package adds four visible object-matching conjectures:

- `AX_TPC_BERNSTEIN_MOMENT_IDENTIFICATION`;
- `AX_TPC_POSITIVE_HVR_MOMENT_IDENTIFICATION`;
- `AX_TPC_PRINCIPAL_AHVR_TRACE_IDENTIFICATION`;
- `AX_TPC_PRINCIPAL_AHVRPNT_ZERO_IDENTIFICATION`.

They identify, respectively,

\[
\begin{aligned}
\text{Bernstein root scale}
&=\text{TPC root-moment sequence},\\
\text{positive-HVR normalized moment}
&=\text{TPC Hausdorff moment},\\
\text{principal-AHVR reference trace}
&=\text{TPC Hausdorff moment},\\
\text{selected principal-AHVRPNT zero statistic}
&=\text{TPC Hausdorff moment}.
\end{aligned}
\]

None of these four structures contains moment-edge saturation, spectral radius
one, cofinal twin pairs, or a positive shifted margin.

The principal-AHVRPNT endpoint additionally supplies fixed-test convergence
for every selected test. The source does not infer a moving-test theorem from
that field.

## 4. Existing project axioms retained as background

`RegisteredProjectBackground` records the following exact inherited facts
without mixing them into the new object-matching axioms:

- native all-slope QQRH, cofinal-slope QQRH, and all-slope angular positivity;
- native HXY, Banach extension, Hilbert representation, and holomorphic
  extension;
- GolPhi and zeta Cayley zero loss, Cayley saturation, and unit-energy
  preservation, while the registered structural Cayley package remains in the
  exact data-level axiom bundle;
- the registered Dirichlet-GRH identity atlas, including its primitive/textbook,
  generalized Cayley, completed-factor, and HVR-propagation frontiers without
  promoting the RH-to-GRH implication to an inhabitant;
- the selected Dedekind-RH endpoint;
- the exact master-family Grand-RH, PLSI, AHVRPNT resolvent exhaustion,
  finite-arithmetic, Ramanujan, global/local conservation, all-automorphic,
  and prime-Laguerre endpoints;
- Bernstein variation one and convergence to its stored spectral radius;
- the positive-HVR support, exact moments, and resolvent germ;
- the principal-AHVR exact spectral measure, summable trace, and determinant
  identity;
- principal-AHVRPNT fixed-test reconstruction and positivity;
- the theoremic moving-Abel target and native eventual fixed-tail provider;
- the selected exact PLSI Fourier core.

This background is available independently of any TPC closure witness.

### Moving-Abel and fixed-tail subchain

The background now also imports two theoremic AHVRPNT closures rather than
adding admissions:

- `MOVING_ABEL_TARGET_NATIVE`, the public moving-Abel target assembled from
  the exact endpoint identity, scalar kernel, and compact anchor;
- `nativeEventualFixedAbscissaTailControl`, the corrected eventual fixed-tail
  estimate. Together with an explicit `SubpolynomialCancellation` input,
  `REGISTERED_FIXED_TAIL_TO_CAUCHY` yields the fixed-abscissa Cauchy node.

These facts support reconstruction and limit control. They do not imply the
TPC shifted-pair edge and are therefore kept in the background component.

## 5. Exact PLSI Fourier-frontier attachments

The existing `selectedCoreFourierAtlas` supplies the exact master-family
equivalences

\[
\begin{aligned}
\text{automorphic weighted }L^1
&\Longleftrightarrow \mathrm{GrandRH}^+,\\
\text{automorphic weighted }L^2
&\Longleftrightarrow \mathrm{GrandRH}^+,\\
\text{positive Toeplitz}
&\Longleftrightarrow \mathrm{GrandRH}^+,\\
\text{registered Bernstein-HVR transfer}
&\Longleftrightarrow \mathrm{GrandRH}^+.
\end{aligned}
\]

The new joint-certificate receivers therefore record

\[
\mathcal J(A,F)
\Longleftrightarrow
\mathrm{TPC}\land P
\]

for each of those four project nodes \(P\). Under the already registered
master-family Grand-RH endpoint, all four project nodes are also supplied as
background witnesses.

## 6. Ramanujan branches remain conditional

Two additional exact receivers attach the joint certificate to

\[
\mathrm{TPC}\land\mathrm{RAMANUJAN}_{GL}
\]

under either of the explicit project interfaces:

- `SatakeRadialCompleteness`;
- `SatakeBalancedMomentCompleteness`.

No selected inhabitant of either completeness interface is introduced in this
batch. The source therefore preserves the project distinction between an
equivalence receiver and a conjectural completeness witness.

## 7. Relationship with QUANTUM_EXCLUSION and MMSM

The frozen main project remains MMSM/QUANTUM_EXCLUSION. Its existing bridge
states, under the physical identification and measurability/soundness inputs,

\[
\mathrm{MMSM}
\Longleftrightarrow
\bigl[\text{all-cell QUANTUM_EXCLUSION zero defect}\bigr]
\land
\bigl[\text{all-cell selected-representation gap is null}\bigr].
\]

Consequently any TPC-equivalent closure node \(P_{\mathrm{TPC}}\) can be carried
along as a conjunction:

\[
P_{\mathrm{TPC}}\land\mathrm{MMSM}
\Longleftrightarrow
P_{\mathrm{TPC}}\land
\text{zero defect}\land\text{null representation gap}.
\]

This is a logical product of two separate programmes, not an identification
between twin primes and NSE regularity. It is documented here but not imported
into `attack-on-tpc`, because `BTierLeanTreeMirror` is a separate package and
the current TPC manifest has not been changed.

## 8. Admission boundary

The new selected assumptions are exactly:

1. one factorial-series analytical package;
2. four native endpoint object identifications.

The equivalence atlas uses those assumptions but asserts no TPC node. The
first theorem asserting the complete closure network is
`REGISTERED_NATIVE_ANALYTIC_CLOSURE_NETWORK`; it visibly consumes the existing
`REGISTERED_TPC_FROM_ORDERED_WEIL`, whose terminal arithmetic input is the
already registered cofinal shifted-Weil-margin admission.

Thus exact representation, object matching, and the conjectural arithmetic
growth witness remain separately auditable.

## 9. Native work target

The explicit target is

```text
+AttackOnTPC.ConjecturalNativeEndpointAdmitted:leanArts
```

on `leaner-e-12`.

The target contains axiom-report commands for the factorial receiver, generic
native endpoint equivalences, exact Fourier attachments, the equivalence atlas,
and the asserted closure network. Source preparation is not a native pass;
compiler state must be recorded separately by the assigned E: worker.
