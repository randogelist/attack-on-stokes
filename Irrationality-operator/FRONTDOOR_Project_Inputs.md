# FRONTDOOR — selected project inputs for an axiomatic assembly

**Project:** Number-Theory  
**Branch:** main  
**Date:** 6 December 2026  
**User authorization:** project theorems may be used as axiomatic inputs.  
**Status:** exact input selection; no new native compilation, submission, or unconditional proof claim.

## Recommended cut

Use two high-level project inputs for the soft A-Tier route:

1. `AX_GENERAL_WITNESSED_FRONTIER_CORE` — the arithmetic and topology part of the existing GENERAL_WITNESSED_FRONTIER B-Tier theorem.
2. `AX_FRONTIER_CRITICAL_MEASURE` — the general two-scale critical-measure implication extracted from the proof of that theorem.

These are proposed formal interface names. They are not names of historical native-checked Lean declarations. Their mathematical sources already exist in the project B-Tier text, and their exact hypotheses remain explicit.

The exact native arithmetic declarations listed below can supply the finite specialization and later replacement of the axioms. They need not all become separate assumptions of the high-level assembly.

## 1. AX_GENERAL_WITNESSED_FRONTIER_CORE

Source: NUMBER_FRONTIER_General_Theorem.md, Sections 1–3, working label GENERAL_WITNESSED_FRONTIER. The source has a complete B-Tier argument and explicitly records that the generalization has not been natively compiled.

Let a system S consist of integers \(p_0\in\mathbb Z\), \(q_0\ge1\), natural integer sequences \(q_n,r_n,w_j\), and the admission conditions

\[
q_{n+1}=r_nq_n,
\qquad w_j\ge4,
\qquad w_j\le w_{j+1},
\qquad w_j\longrightarrow\infty,
\qquad r_{j-1}\ge2w_j.
\]

Define the alphabets, evaluations, and family by

\[
M_j=\lfloor r_{j-1}/w_j\rfloor,
\quad
X(c)=p_0/q_0+\sum_{j\ge1}c_j/q_j,
\quad
H(S)=\{X(c):1\le c_j\le M_j\}.
\]

The selected core supplies:

- convergence uniform over all admitted codes;
- exact integer prefixes, with \(p_{n+1}=r_np_n+c_{n+1}\);
- the positive residual \(0<q_nX-p_n\le2/w_{n+1}\to0\);
- irrationality of every output;
- injective continuous coding;
- compactness, perfectness, and continuum cardinality of \(H(S)\).

Thus FRONTDOOR's new proof may apply this theorem after proving that its particular clipped weights satisfy admission. It need not reconstruct all-code irrationality and compact coding from the beginning in the first conditional assembly.

This input does not assume the FRONTDOOR parameter interpolation, its prescribed dimensions, strict nesting, or finite positive critical measure.

## 2. AX_FRONTIER_CRITICAL_MEASURE

Source: the general cylinder and two-scale mass argument in NUMBER_FRONTIER_General_Theorem.md, Section 4.2, extracted with the bounded critical-balance hypothesis. The extraction and its explicit cover-width formulation are recorded in the A-Tier skeleton's geometry review.

For the same admitted system, set

\[
N_n=\prod_{j=1}^nM_j,
\qquad D_n=\frac2{w_{n+1}q_n}.
\]

The precise reusable implication is

\[
\begin{gathered}
\operatorname{Admitted}(S),\qquad 0<d<1,\\
\exists c,C>0,\ \exists n_0,\ \forall n\ge n_0,
\qquad c\le N_nD_n^d\le C
\end{gathered}
\]

\[
\Longrightarrow\qquad
0<\mathcal H^d(H(S))<\infty.
\]

The generic admitted-system construction supplies the cylinder probability, rational-grid interval count, finite covers, and shrinking widths used in this implication. In the lower-level skeleton, those ingredients are exposed as `InteriorGeometry`; the present higher-level cut packages their existing general construction with the generic measure argument.

This is a new formal extraction of an existing B-Tier proof, not an already identified native theorem. Its balance hypothesis must still be proved for the specific FRONTDOOR weights. Neither dimension equality nor FRONTDOOR is an input.

## 3. Exact existing Lean declarations available underneath

All short declaration names in this table belong to namespace `IrrationalityOperator.Intermediate`.

| Declaration | Exact contribution | Role in the selected route | Evidence recovered |
|---|---|---|---|
| `E01_integer_form_soundness` | `SmallIntegerForms x → Irrational x` | Underlying soundness theorem; not an additional independent axiom when the selected general core already supplies irrationality | Saved native work pass at its recorded source |
| `E11_cubic_denominator_step` | `cubicDenominator b (n+1) = cubicFactor b n * cubicDenominator b n` | Direct finite specialization helper, with the shifted denominator adapter | Saved native work pass |
| `E11_cubic_denominator_pos` and cast helpers | Positivity and real/integer representations of the denominator and factor | Direct type/index adapters | Same E11 module evidence |
| `B10_cubic_summable` | Summability of the all-one cubic series for `2 ≤ b` | Optional anchor-series helper | Saved native work pass |
| `B10_cubic_value_eq` | Identifies `cubicValue b` with its displayed all-one series | Optional anchor identification | Same B10 module evidence |
| `B11_cubic_integer_witness` | Explicit residual for the all-one value `cubicValue b` | Optional anchor regression check; does not cover arbitrary admitted digits | Saved native work pass |
| `FrontierPrefix_clearing` / `FrontierPrefix_integer_clearing` | One nested denominator clears a variable-digit prefix | Useful replacement for the general core's prefix part when removing the research axiom | Prepared source; no native pass established in the inspected records |
| `FW_quadratic_irrational` | A positive quadratic residual bound implies irrationality | Optional prepared adapter; the new skeleton also has a direct E01 adapter | Prepared source; no native pass established in the inspected records |

The historical work checks do not establish final certification or verify every current transitive dependency. A copied axiom must preserve the exact source statement, including positivity, base, and growth hypotheses.

## 4. What still gets proved in FRONTDOOR

For each fixed \(b\ge2\) and \(s\in[0,1]\), use the actual definitions

\[
q_n=b^{3^{n+1}}+1,\qquad
p_0=b^2-b+2,\qquad
a_s=\frac{2(1-s)}{1+2s},
\]

\[
w_j(s)=\min\!\left\{\left\lfloor r_{j-1}/2\right\rfloor,
\max\!\left\{(j+2)^2,\lceil q_{j-1}^{a_s}\rceil\right\}\right\}.
\]

The concrete assembly must establish:

1. Admission: all the general theorem's hypotheses for these clipped weights, including nondecreasing weights and their divergence.
2. Independent identifications: the all-one code equals the literal \(\alpha_b\) series; the endpoint alphabets give \(H_{b,0}=T_b\) and \(H_{b,1}=H_b\); the prefix and tail place all outputs in the designated interval.
3. Ordinary nesting: increasing \(s\) enlarges the alphabets, hence \(H_{b,s}\subseteq H_{b,t}\).
4. Critical balance: for every \(0<s<1\), prove \(c\le N_nD_n^s\le C\) eventually for the actual cubic system.
5. Apply the two selected inputs and derive all dimensions, strict nesting, and the final record.

Critical balance remains the principal new specialization bridge. It follows from eventual unclipping and the summable rounding errors, giving

\[
N_n\asymp q_n^{1-a_s/2},\qquad
D_n\asymp q_n^{-(1+a_s)},\qquad
1-a_s/2=s(1+a_s).
\]

Keeping this estimate explicit prevents a dimension assumption from being hidden in the axiomatic input. The existing pinned measure-to-dimension theorem, ambient real-line bound, and elementary order adapters then yield both endpoint dimensions and strict nesting.

## 5. Inputs that do not replace these obligations

`B07_lacunary_irrational_iff_cofinal_support` retains a subexponential digit-growth hypothesis that fails for maximal FRONTDOOR alphabets at positive dimensions. Removing that hypothesis would change the theorem. The all-one witnesses in B11 and the countably indexed family in B13 likewise do not supply all-code geometry.

`E02_exact_denominator_clearing` uses the product of term denominators. That is not the single nested denominator \(q_n\) needed for the sharp FRONTDOOR residual. Use the nested-prefix interface or the selected general core.

No inspected exact HVR, AHVRPNT, BKQR, GGH, or NSE statement supplies the needed admitted-code or critical-measure implication. The current general frontier construction precedes its HVR realization. An additional typed identification theorem would be needed to route those results into this proof.

`ArithmeticCertificate`, `TopologyCertificate`, `InteriorMeasureCertificate`, and `CriticalMeasureBridge` are receiving interfaces. Their existence is not evidence that the corresponding providers have been proved.

## 6. Imported mathematical foundations

The skeleton also uses ordinary pinned library results, including the uniform finite laws and product measure, Hausdorff mass and covering bounds, `dimH_of_hausdorffMeasure_ne_zero_ne_top`, `dimH_mono`, `Real.dimH_univ`, and perfect-set/cardinality results. These are Mathlib foundations at `db584cd6d46c92f209a44c0f1c829460d327499d`, not newly discovered project-native endpoints.

The recommended soft route uses the two high-level project interfaces above, with the existing finite arithmetic helpers as needed. Its final axiom list must name the exact selected interfaces. Replacing them later by their checked project proofs is a separate formal step; treating them as axioms does not by itself promote FRONTDOOR to an unconditional formal proof.

## Sources

- NUMBER_FRONTIER_General_Theorem.md, Sections 1–4.2: general theorem and reusable cylinder argument.
- FRONTDOOR_A_Tier_Skeleton.md and its source overlay: exact receiving interfaces, lower-level geometry inputs, and prepared assembly.
- [Edge01](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/Irrationality-operator/Intermediate/Edge01.lean), [Edge11](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/Irrationality-operator/Intermediate/Edge11.lean), [Bridge10](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/Irrationality-operator/Intermediate/Bridge10.lean), [Bridge11](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/Irrationality-operator/Intermediate/Bridge11.lean).
- Saved ADMISSION_EVIDENCE.json: historical module-specific native work receipts. No new CI state was read.
