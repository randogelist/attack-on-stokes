# Frontier witness extension — prepared source

Status: A-Tierable mathematical arithmetic core; source candidates only.
No new native work pass, final certification, database admission, or operator theorem is recorded here.

The canonical NUMBER_FRONTIER_1 statement is preserved. The new working target is
NUMBER_FRONTIER_1_WITNESS_PRESERVING_EXTENSION.

## Exact developed arithmetic target

For every integer b >= 2 and every h : Nat -> Nat, define
a_0 = b and a_(n+1) = a_n^3 + (a_n+1) h_n.
Set q_n = a_n+1 and f_n = a_n(a_n-1)+1+h_n.
Then q_(n+1)=f_n q_n.

Allow c_0=c_1=1 and
1 <= c_n <= floor(f_(n-1)/(n+1)^2) for n >= 2.
Let X = sum_n c_n/q_n and p_0=1,
p_(n+1)=f_n p_n+c_(n+1).

The reviewed paper argument proves convergence and
0 < q_n X-p_n <= 2/(n+2)^2.
It also gives X-p_n/q_n >= 1/q_(n+1).

For integers A,B,C,D with Delta=AD-BC != 0, define
Y=(AX+B)/(CX+D), P_n=A p_n+B q_n, Q_n=C p_n+D q_n.
The pole is uniformly excluded:
|CX+D| >= 1/(2 q_(|C|+1)).
With K=4|Delta|q_(|C|+1), one has
0 < |Q_n Y-P_n| <= K/(n+2)^2.
For every positive denominator bound M, index n=KM excludes
every rational u/m with 1 <= m <= M. In particular, Y is irrational.

This construction introduces no unresolved irrationality or denominator-admission
hypothesis. The full-family tail and explicit pole bounds still need Lean
implementation; their reviewed paper proofs do not constitute native evidence.

## Prepared modules

| Module | Public role |
| --- | --- |
| Intermediate.FrontierPrefix | General weighted prefix clearing; perturbed-cubic identity and positive factor |
| Intermediate.FrontierMobius | Exact matrix residual; sign-aware SmallIntegerForms transport; affine HVR and scalar rank-one identities |
| Intermediate.FrontierWitness | Quadratic residual adapter; irrationality and one-index rational denominator exclusion |
| Intermediate.FrontierCubicBridge | Concrete affine readout of B11 with its existing all-index integer witnesses |

Every prepared declaration has a proof body. The candidates have received static
review but have not been compiled. In particular, FrontierCubicBridge is a scalar
readout bridge; it does not assert construction of a Hilbert-space operator.

## Local admission order

First build the independent FrontierPrefix and FrontierMobius edges.
After their required endpoints exist, build FrontierWitness and
FrontierCubicBridge. The latter also depends on the existing B11 source.
Only matching native result evidence may promote an individual target.

For the full new family, the remaining implementation edges are:

1. Recurrence growth, alphabet bounds, summability and uniform scaled tails.
2. The explicit first-omitted-term bound and uniform rational-pole separation.
3. Assembly of the quantitative transported irrationality endpoint.

Compactness, perfection, continuum cardinality, Hausdorff dimension, binary
transcendence, irrationality-exponent classification, and the genuine HVR operator
realization are separate reviewed paper extensions and separately tracked
formalization targets.

## Pinned preparation inputs

Source APIs inspected at attack-on-stokes main commit
8bcd9293ff42cbd3ea1b604c79a99b6c4c22f92b.

- Intermediate.Core.SmallIntegerForms
- Intermediate.Edge01.E01_integer_form_soundness
- Intermediate.Bridge10.B10_cubic_irrational
- Intermediate.Bridge11.B11_cubic_integer_witness

Exact declaration names are in namespace IrrationalityOperator.Intermediate.

Compatible package profile:
- Lean: leanprover/lean4:v4.33.0
- Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d

The package default target remains FamilyCertificate. The new modules are
individually addressable Intermediate targets. No compiler request is included
in this source preparation.
