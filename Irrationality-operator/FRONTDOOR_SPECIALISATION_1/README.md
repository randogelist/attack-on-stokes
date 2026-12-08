# FRONTDOOR_SPECIALISATION_1

## Canonical node–bridge layout

The public native package now lives in [NATIVE_PACKAGE](NATIVE_PACKAGE/README.md).
Its [SUB_PACKAGE_MAIN.lean](NATIVE_PACKAGE/SUB_PACKAGE_MAIN.lean) is the
mandatory target import; [SPINE.json](NATIVE_PACKAGE/SPINE.json) records the
named WX nodes and numbered bridge supplications. Each original WX directory
retains its B-Tier TXT and a public compatibility facade. The original source
paths referenced below remain usable as compatibility imports. WX09 is
optional and is not included in the mandatory opt-in library. The main and
conditional theorem statements, proof bodies, existing assumptions, and
project goal are unchanged. This structural migration is uncompiled.

**Repository:** randogelist/attack-on-stokes  
**Package:** Irrationality-operator/FRONTDOOR_SPECIALISATION_1 (isolated opt-in package)  
**Working branch:** main  
**Target:** T3 — FRONTDOOR prime-local resolvent algebraic independence  
**Classification:** B-Tier research target; unproved and not Lean-verified

This directory develops the FRONTDOOR specialization of prime-local resolvent algebraic independence. It is a new research target built over the existing FRONTDOOR parameter space. It does not modify, weaken, or reclassify the certified parent theorem.

## Target

For every \(b\ge2\) and \(0<s<1\), construct an infinite admissible prime set \(\mathcal P_0\), prime-local probability measures \(\nu_p\), and a set \(G_{b,s}\subseteq H_{b,s}\) such that

\[
\mathcal H^s(H_{b,s}\setminus G_{b,s})=0
\]

and

\[
\boxed{
\{\mathscr R_{p,\omega(x)}:p\in\mathcal P_0\}
\text{ is algebraically independent over }\mathbb Q(z)
}
\]

for every \(x\in G_{b,s}\).

The exact theorem and its derivation are in PROOF_SPINE.md.

## Parent theorem

The parent theorem is

~~~lean
NumberTheory.Frontdoor.frontdoor_native
  (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
~~~

Its source is ../Frontdoor/ProjectAssembly.lean; its mathematical statement and proof record are ../FRONTDOOR.md and ../FRONTDOOR_SPINE.md.

The parent FRONTDOOR theorem remains unchanged and retains its existing A-Tier evidence.

## Core construction

For an admissible code \(c=(c_0,c_1,\ldots)\), use the exact Lean indexing

\[
q_j=\operatorname{denom}(b,j)=b^{3^{j+1}}+1,
\qquad
a_j(c)=\frac{c_j}{q_{j+1}},
\]

and define

\[
A_c(t)=1+\sum_{j\ge0}a_j(c)t^{j+1}.
\]

For each prime-local probability measure \(\nu_p\) on \([0,1]\), define

\[
C_{p,c}=\int A_c\,d\nu_p,
\qquad
d\nu_{p,c}=\frac{A_c}{C_{p,c}}d\nu_p,
\]

\[
\mathscr R_{p,c}(z)=
\int_0^1\frac{d\nu_{p,c}(t)}{z-t}.
\]

The exact digit-variation formula, finite-block rational dominance argument, scalar-to-function reduction, and critical-Hausdorff transfer are developed in PROOF_SPINE.md.

## Proof-spine files

- PROOF_SPINE.md — exact target and ordered mathematical derivation.
- WX_OBLIGATIONS.md — explicit open research interfaces, with dependency order.
- SOURCE_AUDIT.md — source-supported results, new constructions, and evidence boundaries.

## Endpoint subfolders

Each spine endpoint has its own directory, with its precise obligation, prerequisites, downstream dependencies, first proof task, and evidence boundary.

| Endpoint | Directory | Obligation |
|---|---|---|
| WX01 | [WX_PADIC_RESIDUE_MAP](WX_PADIC_RESIDUE_MAP/README.md) | p-adic residue map and codimension bound |
| WX02 | [WX_KREIN_PADIC_INTERSECTION](WX_KREIN_PADIC_INTERSECTION/README.md) | Positive Krein subspace intersected with residue kernel |
| WX03 | [WX_FIXED_PRIME_SCALING](WX_FIXED_PRIME_SCALING/README.md) | Growing truncations at each fixed prime |
| WX04 | [WX_PRIME_LOCAL_SPECTRAL_LIMIT](WX_PRIME_LOCAL_SPECTRAL_LIMIT/README.md) | Nondegenerate prime-local spectral limits |
| WX05 | [WX_PRIME_COVARIANCE_MOMENT_RANK](WX_PRIME_COVARIANCE_MOMENT_RANK/README.md) | Fixed-block covariance-moment rank |
| WX06 | [WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE](WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE/README.md) | Finite-block algebraic dominance |
| WX07 | [WX_FUNCTION_SPECIALISATION](WX_FUNCTION_SPECIALISATION/README.md) | Rational specialization of functional relations |
| WX08 | [WX_FRONTDOOR_HAUSDORFF_TRANSFER](WX_FRONTDOOR_HAUSDORFF_TRANSFER/README.md) | Critical Hausdorff null-set transfer |
| WX09 | [WX_AX_PRIME_FAMILY_IDENTIFICATION](WX_AX_PRIME_FAMILY_IDENTIFICATION/README.md) | Optional registered AX family identification |

The mandatory spine is WX01–WX08. WX09 is a separate, optional AX identification layer. All nine remain open; the folder organization is not evidence of closure.

**Spectral normalization checkpoint:** the present unscaled relative-pencil normalization has a collapse obstruction documented in [WX04](WX_PRIME_LOCAL_SPECTRAL_LIMIT/README.md). WX05 must be instantiated using a nondegenerate prime-sensitive construction. The original specialization target is unchanged.

## Direct conditional formal closure

[CONDITIONAL_CLOSURE.md](CONDITIONAL_CLOSURE.md) indexes the all-eight-WX receiver and its exact module target. WX03 is explicit in the direct receiver; the existing seven-input main remains available separately.

## Prepared conditional Lean assembly

The following source files contain proof bodies and typed research interfaces, but have not been elaborated or compiled by Lean.

- [Core_uncompiled.lean](Core_uncompiled.lean): actual FRONTDOOR digit code, rational Beukers pencil, resolvent family and exact polynomial tests.
- [Main_uncompiled.lean](Main_uncompiled.lean): seven independent WX input records (WX01, WX02, WX04–WX08), with WX03 derived internally from WX02; scalar nullity, countable exceptional-set union, functional independence and critical Hausdorff transfer.
- [MainAX_uncompiled.lean](MainAX_uncompiled.lean): optional WX09 endpoint-identification extension, using the existing LanglandsAssembly types for explicit HVR/AHVR/AHVRPNT identification.

Every endpoint directory contains an `Input_uncompiled.lean` file:

- WX01: [WX_PADIC_RESIDUE_MAP/Input_uncompiled.lean](WX_PADIC_RESIDUE_MAP/Input_uncompiled.lean)
- WX02: [WX_KREIN_PADIC_INTERSECTION/Input_uncompiled.lean](WX_KREIN_PADIC_INTERSECTION/Input_uncompiled.lean)
- WX03: [WX_FIXED_PRIME_SCALING/Input_uncompiled.lean](WX_FIXED_PRIME_SCALING/Input_uncompiled.lean)
- WX04: [WX_PRIME_LOCAL_SPECTRAL_LIMIT/Input_uncompiled.lean](WX_PRIME_LOCAL_SPECTRAL_LIMIT/Input_uncompiled.lean)
- WX05: [WX_PRIME_COVARIANCE_MOMENT_RANK/Input_uncompiled.lean](WX_PRIME_COVARIANCE_MOMENT_RANK/Input_uncompiled.lean)
- WX06: [WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE/Input_uncompiled.lean](WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE/Input_uncompiled.lean)
- WX07: [WX_FUNCTION_SPECIALISATION/Input_uncompiled.lean](WX_FUNCTION_SPECIALISATION/Input_uncompiled.lean)
- WX08: [WX_FRONTDOOR_HAUSDORFF_TRANSFER/Input_uncompiled.lean](WX_FRONTDOOR_HAUSDORFF_TRANSFER/Input_uncompiled.lean)
- WX09: [WX_AX_PRIME_FAMILY_IDENTIFICATION/Input_uncompiled.lean](WX_AX_PRIME_FAMILY_IDENTIFICATION/Input_uncompiled.lean)

The principal declaration is:

~~~lean
theorem FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE
    (W : WXInputs) :
    T3Target W.primes W.WX04.measure
~~~

`FRONTDOOR_T3_OF_WX` gives the existential form. `FRONTDOOR_T3_WITH_AX_IDENTIFICATION` adds the optional WX09 exact-type AX transport. WX03 is derived from WX02, so the base receiver has seven independent input records and the extended receiver adds the WX09 identification data. Each remaining research assumption is an explicit typed parameter: no global axiom declaration, proof of an inhabitant of the input packet, or unconditional T3 claim is introduced.

The core target `FrontdoorSpecialisation1` is registered as an opt-in library in the existing `Irrationality-operator/lakefile.toml`. It reuses the parent package's pinned Lean 4.33.0 toolchain and committed `lake-manifest.json`; the existing default target remains unchanged. The optional `MainAX_uncompiled.lean` remains outside this core build because it additionally imports `LanglandsAssembly`. The parent package's certified targets and historical evidence are untouched.

The prepared Lean interface retains the same Beukers pencil but exposes a positive scale \(a_{p,K}\) as open construction data. For generalized eigenvalues \(\lambda_{p,K,i}=\beta_{p,K,i}^{-1}>0\), its compactified nodes are
\[
t_{p,K,i}=\frac{1}{1+a_{p,K}\lambda_{p,K,i}}
=\frac{\beta_{p,K,i}}{\beta_{p,K,i}+a_{p,K}}.
\]
The case \(a_{p,K}=1\) is the original obstructed normalization. The existence of a scale and subsequence producing a prime-sensitive family satisfying WX05 is not established.

WX01's residue matrix is a typed open input; its identification with the source-specific principal parts is still required. WX02 records an actual rational coefficient-height budget; no unproved polynomial integer-height bound is imposed. WX04's deformation regularity conditions and WX06's elementary alphabet/grid estimates remain explicit technical hypotheses for later discharge. WX09 does not identify a free determinant or statistic with the source construction automatically.

## Arithmetic and spectral source

The starting point is the uploaded paper Zetahyperbolic (3) (1) (1).pdf, especially:

- Theorems 5.1 and 5.2: two-variable Beukers measure and Krein pencil.
- Theorems 6.1 and 6.3: p-adic local pole structure and explicit positive subspace.
- Theorems 6.7 and 6.9: multi-weight Krein and multi-pole extensions.
- Theorem 6.10(2): vanishing quadratic growth of the derivative determinant.
- Section 7: proposed combination of p-adic residue-annihilating subspaces with the positive Krein cone as a future route toward algebraic independence.

The paper does not supply the fixed-prime limiting measures or the covariance-moment rank theorem. These are explicit new obligations, not inherited conclusions.

## AX boundary

Candidate existing inputs are AX_HVR_RESOLVENT, AX_HVR_BERNSTEIN, AX_PRINCIPAL_AHVR, and AX_PRINCIPAL_AHVRPNT. They are abstract endpoint contracts and do not automatically identify a prime-indexed family of measures. Any family-level transport must be proved explicitly.

AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE is a separate odd-zeta Gram input; it is not silently treated as a field of the registered AxiomEndpointBatch.

## Evidence boundary

- This specialization is B-Tier derivation only.
- No algebraic-independence conclusion is currently claimed.
- The original FRONTDOOR theorem is not modified.
- The core conditional library target is prepared for an explicitly assigned native E: worker; no compilation result is claimed.
- No worker assignment, Lean compilation, kernel audit, final certification, database admission, or publication is claimed.
- Every WX item remains open until separately proved and evidenced.
