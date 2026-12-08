# Cofinal normalized spectral zero count

Status: B-Tier prepared source; uncompiled.

For each fixed centered completed function F, take a supplied sequence
B_n -> +infinity with an exact ResolventDecomposition at every anchor.
This is an additional analytic provider, not a conclusion of the
single-anchor theorem.

Define D_F(B) = B (fullResolvent(F,B) - criticalResolvent(F,B)).
By the existing Hilbert-Schmidt energy identity this is also
B (Re(F'(B)/F(B)) - B ||R_B||_HS^2).

Each fixed off-axis zero rho=beta+i gamma contributes a normalized
kernel B(B-beta)/((B-beta)^2+gamma^2), tending to 1. Its coefficient
is the integer multiplicity of rho. The proof uses positive measure
restriction to bound any finite subcollection by the full deficit.
A finite collection exhausting the off-axis zeros gives equality by
the conull zero support and vanishing on-axis kernel.

Consequences:
- A finite off-axis set yields a limit equal to its total multiplicity.
- An infinite off-axis set forces the normalized deficit to tend to
  +infinity, by finite lower bounds of arbitrarily large cardinality.
- Reflection gives a pair of distinct off-axis zeros whenever one
  exists, hence every finite nonzero count is at least two.
- The cofinal smallness criterion is existence of a fixed c < 2 with
  D_F(B_n) <= c frequently. This is equivalent to PLSI conservation
  under the explicit cofinal decomposition provider. Merely requiring
  infinitely many individual values less than two is not sufficient.

The family formulation replaces the spectral coordinate of the
independent four-sector master. The three arithmetic coordinates
remain unchanged. The cofinal decomposition may include strong
analytic normalization conditions; its existence has not been proved.
There is no uniform approximation over the unbounded zero set,
and no claim of an independent prime-only operator construction.

Main theorem:
MasterPackage.LanglandsCofinalZeroCount.
  ROOT_IFF_COFINAL_SMALLNESS_AND_ARITHMETIC

Source: MasterPackage/LanglandsCofinalZeroCount_uncompiled.lean
Unified source revision: a43e97b857816c63c06e39dee39785df020d7044
Prepared native target:
+MasterPackage.LanglandsCofinalZeroCount_uncompiled:leanArts

No new explicit axiom or admitted proof on static source inspection.
No native compilation, final certification, project-goal change,
worker dispatch, or provider-pin change.
