# FRONTDOOR_SPECIALISATION_1

**Repository:** randogelist/attack-on-stokes  
**Package:** Irrationality-operator  
**Working branch:** main  
**Target:** T3 — FRONTDOOR prime-local resolvent algebraic independence  
**Classification:** B-Tier research target; unproved and not Lean-verified

This directory develops the FRONTDOOR specialization of prime-local resolvent algebraic independence. It is a new research target built over the existing FRONTDOOR parameter space. It does not modify, weaken, or reclassify the certified parent theorem.

## 1. Parent theorem and inherited parameter space

The parent theorem is

~~~lean
NumberTheory.Frontdoor.frontdoor_native
  (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
~~~

Its source is ../Frontdoor/ProjectAssembly.lean; its mathematical statement and proof record are ../FRONTDOOR.md and ../FRONTDOOR_SPINE.md.

For \(b\ge2\) and \(0<s<1\), use the existing family

\[
H_{b,s}=
\left\{
\frac{p_0}{q_0}+\sum_{j\ge1}\frac{c_j}{q_j}:
1\le c_j\le M_j(s)
\right\},
\]

with the exact FRONTDOOR definitions

\[
q_j=b^{3^{j+1}}+1,\qquad
r_j=q_{j+1}/q_j,\qquad
p_0=b^2-b+2,
\]

\[
w_j(s)=\min\!\left\{
\left\lfloor\frac{r_{j-1}}2\right\rfloor,
\max\!\left\{(j+2)^2,
\left\lceil q_{j-1}^{\,2(1-s)/(1+2s)}\right\rceil\right\}
\right\},
\qquad
M_j(s)=\left\lfloor\frac{r_{j-1}}{w_j(s)}\right\rfloor.
\]

The code is \(\omega=(c_1,c_2,\ldots)\), and \(x_b(\omega)\) denotes its FRONTDOOR value. The established FRONTDOOR theorem supplies compactness, unique coding, irrationality, \(\dim_H H_{b,s}=s\), and

\[
0<\mathcal H^s(H_{b,s})<\infty.
\]

Only the interior range \(0<s<1\) is used here.

## 2. FRONTDOOR digit deformation

For an admissible code \(\omega\), define

\[
A_\omega(t)=1+\sum_{j\ge1}\frac{c_j}{q_j}t^j.
\]

The required analytic preliminaries are to prove uniform convergence on \([0,1]\), positivity there, and the continuity properties in the code parameter needed below. These are to be derived from the actual FRONTDOOR digit bounds, not inserted as assumptions without proof.

## 3. Prime-local spectral input

Let \(\mathcal P_0\) be an explicitly specified infinite admissible set of primes. The first arithmetic candidate is a congruence-restricted family such as primes \(p\equiv1\pmod 9\), subject to the exact pole and valuation hypotheses of the chosen construction.

For each \(p\in\mathcal P_0\), construct finite rational Hankel pencils

\[
G_{p,K}(z)=G_{p,K}^{(0)}+zM_{p,K},
\qquad
\Delta_{p,K}(z)=\det G_{p,K}(z).
\]

After a specified normalization, their roots are to lie in \([0,1]\). If \(h_{p,K}=\deg\Delta_{p,K}\), define

\[
\nu_{p,K}=\frac1{h_{p,K}}
\sum_{j=1}^{h_{p,K}}\delta_{\lambda_{p,K,j}}.
\]

The new spectral-limit obligation is to prove

\[
\nu_{p,K}\Rightarrow\nu_p
\]

for a probability measure \(\nu_p\) on \([0,1]\), with the corresponding normalized logarithmic derivatives converging locally uniformly off the support. The limiting measure must retain an exact identification with the prime-local Hankel data.

The finite-dimensional Hankel and \(p\)-adic results in the existing spectral project are candidate inputs to this construction; they do not, by themselves, supply these fixed-prime limits.

## 4. Deformed prime-local resolvents

For \(p\in\mathcal P_0\), set

\[
C_{p,\omega}=\int_0^1 A_\omega(t)\,d\nu_p(t),
\qquad
d\nu_{p,\omega}(t)=
\frac{A_\omega(t)}{C_{p,\omega}}\,d\nu_p(t),
\]

and

\[
\boxed{
\mathscr R_{p,\omega}(z)=
\int_0^1\frac{d\nu_{p,\omega}(t)}{z-t},
\qquad z\in\mathbb C\setminus[0,1].
}
\]

Positivity of \(A_\omega\) makes \(\nu_{p,\omega}\) a probability measure once the preceding convergence and normalization statements are proved.

An exact single-digit variation identity is available. Write

\[
m_{p,j}=\int_0^1t^j\,d\nu_p(t),
\qquad
S_{p,j}(z)=\int_0^1\frac{t^j}{z-t}\,d\nu_p(t).
\]

If the admissible digit \(c_j\) is changed by \(\delta\), then

\[
\mathscr R_{p,\omega+\delta e_j}(z)
-\mathscr R_{p,\omega}(z)
=
\frac{\delta/q_j}
{C_{p,\omega}+\delta m_{p,j}/q_j}
\left(
S_{p,j}(z)-m_{p,j}\mathscr R_{p,\omega}(z)
\right).
\]

This identity is a variation formula, not an independence theorem. The proof must show that its directions actually separate polynomial relations for the constructed family of prime-local measures.

## 5. Target theorem — FRONTDOOR_T3

For every \(b\ge2\) and \(0<s<1\), construct an infinite admissible prime set \(\mathcal P_0\) and a set \(G_{b,s}\subseteq H_{b,s}\) such that

\[
\boxed{
\mathcal H^s(H_{b,s}\setminus G_{b,s})=0
}
\]

and, for every \(x\in G_{b,s}\), with its unique FRONTDOOR code \(\omega(x)\),

\[
\boxed{
\{\mathscr R_{p,\omega(x)}:p\in\mathcal P_0\}
\text{ is algebraically independent over }\mathbb Q(z).
}
\]

Explicitly, for every finite tuple of distinct primes \(p_1,\ldots,p_d\in\mathcal P_0\) and every nonzero polynomial

\[
P\in\mathbb Q(z)[X_1,\ldots,X_d],
\]

one must have

\[
P\big(
\mathscr R_{p_1,\omega(x)}(z),\ldots,
\mathscr R_{p_d,\omega(x)}(z)
\big)\not\equiv0
\]

as a meromorphic identity on the common domain.

Equivalently, for every such finite prime tuple and nonzero \(P\), the exceptional parameter set

\[
E_{P;p_1,\ldots,p_d}
=
\left\{
x\in H_{b,s}:
P(\mathscr R_{p_1,\omega(x)},\ldots,
\mathscr R_{p_d,\omega(x)})\equiv0
\right\}
\]

must satisfy

\[
\mathcal H^s(E_{P;p_1,\ldots,p_d})=0.
\]

Countability of the finite prime tuples and of the polynomials over \(\mathbb Q(z)\) then gives the full-measure conclusion.

## 6. Explicit proof obligations

1. **WX_FIXED_PRIME_LOCAL_PENCIL** — define the exact prime-indexed pencils and their normalization.
2. **WX_PRIME_LOCAL_SPECTRAL_LIMIT** — prove compactness/tightness, weak convergence, and locally uniform resolvent convergence.
3. **WX_PRIME_LOCAL_AX_IDENTIFICATION** — identify the constructed measures with the intended HVR/AHVR and prime-statistic data.
4. **WX_PADIC_COMPATIBLE_FRONTDOOR_DEFORMATION** — show that the prime-local arithmetic fingerprints survive the normalized digit deformation.
5. **WX_FRONTDOOR_ALGEBRAIC_TRANSVERSALITY** — prove that every nonzero polynomial relation has an exceptional set of zero critical Hausdorff measure.

Candidate existing AX interfaces for reuse are AX_HVR_RESOLVENT, AX_HVR_BERNSTEIN, AX_PRINCIPAL_AHVR, AX_PRINCIPAL_AHVRPNT, and the separate AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE. Their abstract endpoint statements do not automatically identify the new prime-local measures; the exact identification remains an explicit obligation.

## 7. Scope and evidence boundary

- This folder is the FRONTDOOR specialization of **T3 algebraic independence**, not the differential-independence target Z18.
- The original NumberTheory.Frontdoor.frontdoor_native theorem remains unchanged and retains its existing A-Tier evidence.
- This specialization is a new B-Tier research target. No algebraic-independence conclusion is currently claimed.
- No new Lean module, Lake target, AX declaration, worker assignment, or compilation request is created by this directory entry.
- Prepared source, native work pass, final certification, database admission, and publication remain separate evidence stages.

## Source anchors

- ../FRONTDOOR.md — exact parameter family and mathematical statement.
- ../FRONTDOOR_SPINE.md — existing certified FRONTDOOR proof spine and evidence.
- ../Frontdoor/Definitions.lean — exact Lean definitions and public statement.
- ../Frontdoor/ProjectAssembly.lean — primary theorem assembly.
- ../../langlands-assembly/LanglandsAssembly/NativeEndpoints.lean — existing HVR/AHVR/AHVRPNT endpoint contracts.
- ../../langlands-assembly/LanglandsAssembly/ATierableAxiomEndpoints.lean — registered AX endpoint layer.
