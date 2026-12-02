# D1-TRANSFER · NSE_AB_DIMENSIONAL_EXTENSION

**B-Tier status.** Open beyond the deductions below.

**Target.** For each stated dimension and fixed positive viscosity, relate the universal whole-space and periodic propositions to the two corresponding Fourier tests. Accept physical transfer only after both domain-to-domain implications are independently supplied. An equivalence of the two transfer questions is a valid intermediate output.

**Hypotheses.** Use the actual native datum, regularity, maximal-front and obstruction contracts on each domain. The arbitrary-dimensional import takes WholeSpaceInputs for every whole-space datum and PeriodicInputs for every periodic datum. Its Euclidean datum is divergence-free Schwartz. A statement on the larger H∞ core needs its own domain argument.

$$
(A_\nu\iff B_\nu)\iff(O_{\mathbb R^3,\nu}\iff O_{\mathbb T^3,\nu}).
$$

### S1

**In three dimensions the A/B equivalence is exactly an equivalence of two obstruction propositions.**

At fixed ν>0, negating universal whole-space solvability gives a smooth datum with no global velocity/pressure. On the periodic side a finite maximal front must exceed every preterminal H¹-squared bound by the H¹ continuation theorem. A finite endpoint Fourier budget would continue that same front past its own endpoint. Conversely a global solution would extend past the finite maximal front, contradicting maximality. Thus ¬A↔O_R and ¬B↔O_T, hence (A↔B)↔(O_R↔O_T).

### S2

**In arbitrary fixed d the supplied whole-space and periodic analytic packages give two separate universal Fourier tests.**

For every divergence-free Schwartz datum on Rᵈ choose its WholeSpaceInputs (front, Friedrichs family and estimates), and for every periodic admissible datum choose its PeriodicInputs (front, Galerkin tower, estimates and approximation). The per-datum equivalences identify regularity with finite viscosity-normalized peak on every window of length n+1. Quantify over each native class to obtain A_d↔F_R and B_d↔F_T.

### S3

**The two possible directions are independently necessary.**

Composition gives (F_R↔F_T)↔(A_d↔B_d). On the 3D obstruction formulation O_R⇒O_T gives B⇒A by contrapositive, and O_T⇒O_R gives A⇒B. Neither logical composition supplies a physical construction of a missing obstruction. A same-domain theorem establishing both propositions for a particular d would also settle that particular equivalence.

Uses [S1](#s1), [S2](#s2).

**Scope of the conclusion.** Both cross-domain implications remain unconstructed in general, as do missing per-datum analytic packages. Shared notation for the two peak tests provides no direction. The all-dimensional Euclidean source uses solenoidal Schwartz data; extending its quantifier to the H∞ core is an additional theorem. The 3D literal C1 and arbitrary-d contracts require separate comparison.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/D1-TRANSFER.txt) · [equivalence_iff_obstruction_transfer](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/NSEABReduction/file_0000000039f88210bb5e4ca0cb74beba-v1/NSEABReduction.lean#L98) · [modified_nse_dimension](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L49) · [fourier_transfer_iff](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L61) · [Datum](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L77)
