# GROSS_ARITHMETIC_BREAKTHROUGH (GAB)

**Version:** 40  
**Status:** B-Tier research dossier  
**Date:** 11 December 2026  
**Branch:** `main`

## Current result: Apéry base case at ζ(3)

Version 40 integrates the Apéry/Zudilin rational-function construction into
the GAB one-seed / cofinal large-jump architecture.

For (d_n=\operatorname{lcm}(1,\ldots,n)), the dossier records the
integer Plücker state

[
\Delta_n=2d_n^3A_n,\qquad X_n=d_n^3C_n,\qquad Y_n=-d_n^3C_n,
]

with

[
Q_n=\Delta_n\zeta(3)+Y_n=d_n^3F_n>0,\qquad Q_n\to0,
]

and the exact reduced Wronskian

[
V_n=-\frac{24d_n^3d_{n+1}^3}{(n+1)^3}\ne0.
]

The nuisance intercept vanishes identically, (X_n+Y_n=0). For every
gamma selector (ho\ne1),

[
\frac{T_{\rho,n}}{\rho-1}=Q_n.
]

Thus the cofinal selector is an exact dilation of the Apéry linear form.
The cubic LCM denominator is controlled by the unconditional PNT
((\log d_n=\psi(n)\sim n)).

## GP-Stokes row realization

The r=3 GP-Stokes coefficient functionals (Lambda_3,Lambda_5) are
independent on the degree-at-most-six polynomial space by the recorded
exact mod-1009 determinant. The dossier constructs a fixed-degree
two-row adapter realizing the Apéry Plücker state. Explicit pivot-column
extraction remains a formalization task.

## Current evidence boundary

- The zeta(3) base case is the established Apéry construction in GAB
  coordinates; it is not a new proof of a new irrationality result.
- The Ferguson Hankel and Beukers integral zeta(3) routes remain separate.
- The universal target (orall k\ge1, zeta(2k+1)\notin\mathbb Q)
  is not claimed.
- No RH input, Lean compilation, worker pass, or A-Tier certification
  is claimed.

## Complete dossier

[Open the complete v40 B-Tier TXT](GROSS_ARITHMETIC_BREAKTHROUGH_B_TIER_v40_APERY_ZETA3_BASE_CASE_20261211.txt)

## Prior development

- [v38 GP Plücker state and reduced Wronskian](GROSS_ARITHMETIC_BREAKTHROUGH_B_TIER_v38_GP_PLUCKER_STATE_WRONSKIAN_20261211.txt)
- [v37 GP coefficient-functional Wronskian](GROSS_ARITHMETIC_BREAKTHROUGH_B_TIER_v37_GP_FUNCTIONAL_WRONSKIAN_20261211.txt)
- [v36 common GP/SOLOBOLO carrier](GROSS_ARITHMETIC_BREAKTHROUGH_B_TIER_v36_COMMON_GP_SOLOBOLO_CARRIER_20261211.txt)
- [v35 one-seed/two-selector dossier](GROSS_ARITHMETIC_BREAKTHROUGH_B_TIER_v35_20261211.txt)
