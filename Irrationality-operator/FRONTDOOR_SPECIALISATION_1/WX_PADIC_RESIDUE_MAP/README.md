# WX_PADIC_RESIDUE_MAP

**Spine endpoint:** WX01  
**Batch:** Arithmetic geometry  
**Status:** Source-derived selected-residue construction prepared; native work check pending. The broader all-residue/multi-pole identification remains open.

## Exact obligation

Construct, for each admissible prime \(p\) and truncation \(K\), an exact rational linear map

\[
\mathfrak r_{p,K}:\mathbb Q[x]_{\le K}\to E_{p,K}
\]

whose coordinates are the selected leading p-adic principal-part coefficients of the multi-pole Beukers functional.

Required output:

- the explicit pole/residue basis;
- the exact target \(E_{p,K}\);
- the matrix entries and their p-adic valuations;
- a proof that the kernel is a rational subspace compatible with the real polynomial coefficient space;
- a rank or codimension estimate.

The paper's local blocks are inputs for this derivation, not a definition of the full map.

## Dependency contract

- Inputs: None; fixed source formulas for the Beukers/multi-pole functional.
- Downstream: WX_KREIN_PADIC_INTERSECTION
- Parent target: FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE.

## First proof task

Derive the exact residue operator on a specified rational polynomial space. Distinguish rational linear equalities from congruence conditions on a lattice; a congruence kernel is not automatically a Q-linear subspace.

## Exact coordinate-kernel refinement

[CoordinateKernel_uncompiled.lean](CoordinateKernel_uncompiled.lean)
constructs an isolating row for every selected column. If \(K\ge p\)
and \(q=p^{\lfloor\log_pK\rfloor}\), then:

* For each positive multiple \(t\le K\) of \(q\), the order-seven
  row with probe \(t\) and pole \(-q\) has a nonzero entry in column
  \(t\) and zero entries in all other columns.
* For \(t=0\), use the order-six row with probe \(q\) and pole \(-q\).
  The source interval forces any active column to be less than \(q\);
  the deepest-layer condition forces it to be divisible by \(q\).
  Hence the only active column is zero, with nonzero entry
  \(1/(6q^7)\).

Conversely all selected rows vanish outside these columns. Thus the
literal rational kernel is
\[
  C_{p,K}=\{v:\ v_{jq}=0\text{ for }0\le j\le\lfloor K/q\rfloor\}.
\]
Taking one isolating row per selected column gives a diagonal
invertible submatrix. Counting the selected column indices yields
\[
  \operatorname{rank}R_{p,K}=1+\lfloor K/q\rfloor,\qquad
  \dim C_{p,K}=K-\lfloor K/q\rfloor .
\]
When the depth is zero, the selected matrix is zero instead; these
positive-depth rank and nullity formulas are not asserted for \(K<p\).

The strengthened exact intersection estimate is
\[
\dim(V\cap C_{p,K})\ge
  \dim V-1-\lfloor K/q\rfloor.
\]
At fixed \(p\) this remains a bounded-codimension restriction. The
coordinate formula makes the possible collapse of prime distinctions
under common spectral scaling especially transparent; it does not
settle WX04 or WX05.

### Single import surface

Downstream modules should import
`FRONTDOOR_SPECIALISATION_1.WX_PADIC_RESIDUE_MAP.Assembly_uncompiled`
for this candidate. The existing public signatures remain unchanged;
the additional public declarations in namespace
`NumberTheory.FrontdoorSpecialisation1` are:

- `WX01_EXACT_KERNEL`
- `WX01_EXACT_RANK`
- `WX01_EXACT_NULLITY`
- `WX01_INTERSECTION_EXACT_LOWER`

These declarations use the original \(K=7h\) coefficient carrier.
The proof modules are registered in the opt-in library. Source
readback and mathematical derivation are not native compilation
evidence.

## B-Tier native package index

The dependency and source map is recorded in [B_TIER_NATIVE_INDEX.md](B_TIER_NATIVE_INDEX.md). It distinguishes verified native library APIs from source-level research inputs and leaves the source-to-matrix construction explicitly open.

## Prepared native subspine — selected deepest residue class

The following new modules construct the existing WX01 input. All are
explicitly uncompiled; they contain proof bodies, not admitted research
axioms. The original interface in Input_uncompiled.lean remains unchanged.

| Subspine edge | Source | Exact result |
|---|---|---|
| WX01.1–3 | [Source_uncompiled.lean](Source_uncompiled.lean) | Rational moment pencil and finite shifted-pole expansion, identical to the existing pencil at the rational part |
| WX01.4 | [Valuation_uncompiled.lean](Valuation_uncompiled.lean) | Exact maximal-depth valuation criterion, rational deepest-term filter, and higher-valuation remainder |
| WX01.2–6 | [Residue_uncompiled.lean](Residue_uncompiled.lean) | Source-derived pole/probe rows, exhaustion of the selected class, nonzero map for K≥p, rank ≤p |
| WX01.5–8 | [Kernel_uncompiled.lean](Kernel_uncompiled.lean) | Exact rational kernel, rank-nullity, real kernel as the real span of the rational kernel, intersection-dimension bridge |
| WX01 capstone | [Assembly_uncompiled.lean](Assembly_uncompiled.lean) | Concrete inhabitant WX01_constructed and strengthened theorem WX01_NATIVE_CONSTRUCTION |

### Mathematical choice and source identification

Use the weight-seven two-variable moment formula already in the shared
Core. This avoids assuming a relation among zeta values. For \(r,t\le K\),
put \(d=|r-t|\). The rational part of the pencil at \(Z=0\) is the
finite sum of the following source terms:

\[
B_{\mathbb Q}(0;r,r)=-\sum_{n=1}^{r}n^{-7},
\qquad
B_{\mathbb Q}(0;r,t)=\frac{1}{6d}
  \sum_{\min(r,t)<n\le\max(r,t)}n^{-6}\quad(r\ne t).
\]

Introducing a rational auxiliary shift \(u\) replaces each \(n^{-j}\)
by \((u+n)^{-j}\). This defines a finite rational function with
actual pole locations \(-n\) and orders seven or six; at \(u=0\) it
is exactly the displayed rational moment formula. This shifted
presentation is a new, explicit construction from the existing
two-variable source, not an identification with the paper's separate
relation-dependent double- and triple-pole functionals.

For prime \(p\ge11\), take
\[
a=\lfloor\log_p K\rfloor,\quad q=p^a
\]
when \(K>0\), using the native Nat.log convention at zero. A nonzero
diagonal summand has valuation \(-7v_p(n)\), and a nonzero
off-diagonal summand has valuation \(-v_p(d)-6v_p(n)\).
All are at least \(-7a\). Equality holds precisely when \(q\mid n\)
and, in the off-diagonal case, \(q\mid d\). All omitted nonzero
summands have strictly greater valuation; the remainder is zero or
has valuation at least \(-7a+1\) when \(a>0\).

**Explicit selection:** take all deepest-layer contributions whose
probe index \(r\) is congruent to zero modulo \(q\), keeping each pole
and each Laurent order separate. The coefficient entries are the
actual source contributions evaluated at \(u=0\), rather than
finite-field residues or an arbitrary lift of a mod-p kernel.
The padded finite row carrier is \(\operatorname{Fin}(p)\times
\operatorname{Fin}(p)\times\operatorname{Fin}(2)\). A row consists of a
probe \(r=iq\), pole \(-(j+1)q\), and its diagonal/off-diagonal order.
Out-of-range rows and inactive terms are zero. When \(a=0\) no
negative p-adic layer is selected.

For every nonzero selected entry the column index \(t\) is also
divisible by \(q\). Since \(K<pq\), there are at most \(p\) such
columns. Therefore
\[
\operatorname{rank}_{\mathbb Q} R_{p,K}\le p,\qquad
\dim_{\mathbb Q}\ker R_{p,K}\ge K+1-p.
\]
For \(K\ge p\) the off-diagonal entry joining \(r=0\) and \(t=q\)
at pole \(-q\) is nonzero, so this is not a zero-matrix construction.

For every rational subspace \(V\) of the original coefficient carrier,
rank-nullity gives
\[
\dim_{\mathbb Q}(V\cap\ker R_{p,K})\ge\dim_{\mathbb Q}V-p.
\]
In particular, if WX02 independently constructs the specified
\(V_K^+\) with \(\dim V_K^+\ge h\), then for \(K=7h\) the
intersection has dimension at least \(h-p\). For each fixed prime,
this is at least \(K/14\) once \(h\ge2p\).

### Boundaries

The selection is a specified realization of the previously unspecified
selected-leading-residue interface. It does NOT annihilate every
residue class or every p-adic pole order. It does NOT identify the
one-variable double/triple-pole functionals under a hypothetical
linear relation with this two-variable source.

The bounded-rank restriction is useful for WX02, but does not itself
establish prime-sensitive limits. In fact, if positive subspaces are
obtained by bounded-codimension compression of a common positive
pencil with the same spectral scaling, the normalized empirical
spectral distributions can lose the prime distinction by eigenvalue
interlacing. WX04 and WX05 must retain their independent prime
separation requirements. No downstream interface was weakened or
replaced.

### Native work-check target

Package: Irrationality-operator

Target:
`+FRONTDOOR_SPECIALISATION_1.WX_PADIC_RESIDUE_MAP.Assembly_uncompiled:leanArts`

Exact exposed declaration:
`NumberTheory.FrontdoorSpecialisation1.WX01_NATIVE_CONSTRUCTION`

The modules are registered in the existing opt-in FrontdoorSpecialisation1
Lake library. Default targets remain unchanged. No native worker has
been explicitly assigned to this target. No Lean/Lake/kernel execution,
CI request, work pass or final certification is claimed.

## Evidence boundary

This folder contains an explicit uncompiled construction for the selected-residue interpretation of the existing endpoint. It declares no new research axiom and claims no compilation or final certification. See [WX register](../WX_OBLIGATIONS.md), [proof spine](../PROOF_SPINE.md), and [source audit](../SOURCE_AUDIT.md).
