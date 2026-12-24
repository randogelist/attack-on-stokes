# PCD ordered analytical attachment (PreLean B-tier)

The recovered integer-FK donor uses a diagonal root sequence. The current
remote matching spine also supports an ordered two-index representation.
Keep these distinct: diagonal G-function limit convergence requires a
subcritical rate; an ordered crossing limit does not.

## Exact reduction

Take the actual q=1 cubic finite-Bernoulli observable W_R(p) and put
R=n+1, ell_j=1/(j+2). Since W_R is continuous, strictly increasing on
[0,1] and W_R(0)=0, W_R(1)=1, there is a unique r_{n,j} in (0,1) with
W_R(r_{n,j})=ell_j. The source theorem PCD_BOND_ALL_LEVELS exposes the
equivalence r_{n,j}≤p iff ell_j≤W_R(p).

Set theta_box(p)=inf_n W_{n+1}(p). Then exactly

    sup_n r_{n,j} ≤ p  iff  ell_j ≤ theta_box(p),
    inf_j sup_n r_{n,j} = inf {p in [0,1] : theta_box(p)>0}
                        = sup {p in [0,1] : theta_box(p)=0}.

The first line uses the ordered-root theorem, not an interchange of limits.
The second follows because ell_j tends to 0 and is positive. No finite-size
rate or interior threshold assumption is required. The model theorem
PCD_BOND_ORDERED_MODEL is a no-extra-hypothesis statement for the explicit
box definition. This is not a kernel receipt; its finite dependencies and
the new source require CI.

## Generalized G-function receiver

Use independent n,j in the rational FK polynomial

    F_{n,j}(v)=(j+2) C_{n+1}(v) - Z_{n+1}(v).
    v_{n,j}=r_{n,j}/(1-r_{n,j}).

PCD_BOND_ORDERED_POLYNOMIAL_EVAL and PCD_BOND_ORDERED_RATIONAL_ROOT,
PCD_BOND_ORDERED_ACTIVITY_ROOT, PCD_BOND_ORDERED_SIMPLE_ROOT give targets
for the rational evaluation, root and simple root. The diagonal is
identified by PCD_BOND_ORDERED_DIAGONAL and PCD_BOND_ORDERED_F_DIAGONAL.

Feed this polynomial and positive simple root into the current analytical
inverse construction for each (n,j), choosing a rational anchor u_{n,j}
near the simple root. The intended finite analytic equation is

    F_{n,j}(Phi_{n,j}(z)) = (1-z) F_{n,j}(u_{n,j}),
    Phi_{n,j}(0)=u_{n,j}, Phi_{n,j}(1)=v_{n,j}.

The new terminal receiver PCD_BOND_ORDERED_G_TERMINAL proves that an
endpoint-correct family yields the ordered box threshold, without asking
for homotopy on every real z (the actual branch is local, containing 0 and
1). PCD_BOND_ORDERED_G_REMOTE then uses the actual physical bridge.

## Exact scope and honest remaining obligations

* Analytical: instantiate the generalized rational inverse function and
  prove the endpoint equality, rational formal series, exponential
  arithmetic bounds and differential-finite classification if asserting
  full Siegel-G membership. The new bridge requires only the terminal
  activity equality, not the classification or arbitrary real-z homotopy.
* Physical q=1: prove theta_external(p)=theta_box(p) for 0≤p≤1 with the
  actual infinite i.i.d. measure. On paper use continuity from above for
  decreasing one-arm events, their intersection equals the infinite
  cluster event on the locally finite lattice, and equality of finite
  marginals with the finite Bernoulli sum. This is the one physical
  hypothesis of PCD_BOND_ORDERED_REMOTE. No diagonal sharpness premise.
* Physical q=2: reuse the exact integer-FK polynomial and ordered receiver,
  supplying monotonicity/normalization of the wired observable, the
  Edwards–Sokal/thermodynamic-limit identification with magnetization,
  and the K=-log(1-p)/2 coordinate transport. General real q remains
  separate from integer-q donor data.
* The remote external repository uses certified rational-bound task
  contracts, not an accessible fixed Lean theorem to import. The local
  externalBond / ExternalSliceMatches symbols are adapter contracts.
  No external proof submission, physical critical-value evaluation, or
  unconditional two-slice closure is claimed.

Source: [Spine/PCDBondOrderedAttachment.lean](../Spine/PCDBondOrderedAttachment.lean).
Opt-in Lake library PCDOrderedAttachment.

## Native CI receipt (2026-12-24)

**PASS**: [Leaner-03 r2 / run 51631886362](https://github.com/randogelist/test/actions/runs/51631886362), source `567d309321a3b47b56f94ba94df1d087ed96cf7e`, target `+Spine.PCDBondOrderedAttachment:leanArts`. Native logs show the requested module built and exit code 0. Scheduler commit `fa6f41e335d997e1023b6f1244b3aaa7c4f3fb2a`. The result verifies the stated model theorem, all-level root constructions and conditional receivers; it does not discharge the physical or inverse-branch inputs, nor assert a separate axiom audit.


## Revised goal after native PASS

The primary objective is now **an unconditional analytical attachment to
the bond slice of the remote-interface adapter**, not evaluation of a
candidate decimal and not the stronger diagonal convergence theorem.

The target is a concretely constructed two-index family of algebraic
analytic inverse germs `Phi : ℕ → ℕ → ℂ → ℂ` such that, for the actual
infinite cubic Bernoulli measure (not a supplied arbitrary function),

    inf_j sup_n p(Phi(n,j,1)) = externalBond(theta_Bernoulli_Z3),
    p(v)=v/(1+v).

The real activity is the real part of the terminal complex value, which is
proved equal to the selected positive real activity. This is the ordered
model of the physical threshold, rather than a single G-function for the
infinite limit.

### A-tier admission order (bond slice)

| ID | Obligation | Evidence / next action |
|---|---|---|
| A00 | All finite levels, ordered quantile, rational polynomial, positive simple root and terminal receiver | **PASS** on Leaner-03 r2: `PCD_BOND_ALL_LEVELS`, `PCD_BOND_ORDERED_RATIONAL_ROOT`, `PCD_BOND_ORDERED_SIMPLE_ROOT`, `PCD_BOND_ORDERED_MODEL`, `PCD_BOND_ORDERED_G_TERMINAL`, `PCD_BOND_ORDERED_G_REMOTE`. The latter two have their explicit hypotheses. |
| A01 | Complexify the actual rational polynomial | Prove its complex evaluation is analytic, vanishes at the selected real activity, and has nonzero complex derivative there by compatibility of polynomial evaluation and derivative under the real-to-complex map. Reuse A00, not an arbitrary supplied analytic function. |
| A02 | Construct the local inverse and rational anchor for each n,j | Use the current `BondSiegelInverseGerm` / `BondSiegelRationalAnalyticBranch` source. Discharge the local inverse identities and choose a disk and rational anchor so the homotopy is analytic on a disk containing 0 and 1. Do not assume a global homotopy. Current source endpoints require their own verification. |
| A03 | Assemble the actual family and remove hterminal | From A01–A02, obtain `Phi n j 1 = (pcdBondOrderedActivity n j : ℂ)` for all n,j. Invoke `PCD_BOND_ORDERED_G_TERMINAL`. No physical input is needed for equality to the explicit ordered box value. |
| P01 | Remove hphysical for the canonical infinite Bernoulli measure | Prove finite marginal equality, decreasing finite one-arm events, their intersection is the infinite-cluster event, and continuity of probability from above. Compose to get theta_Bernoulli_Z3(p) = inf_n W_(n+1)(p) on [0,1]. Invoke `PCD_BOND_ORDERED_G_REMOTE`. |

A01–A03 are one analytical chain and P01 is one physical bridge. Both need
verification to claim unconditional attachment of the analytic representation
to the actual bond observable. For a strict Siegel-G *classification*
claim, additionally formalize rational series coefficients, exponential
arithmetic bounds and differential finiteness; those stronger results are
not prerequisites of the ordered terminal receiver. No diagonal
subcritical-rate estimate is in the new primary target.

### Ising slice follows after the bond spine

For q=2 use the integer-FK donor finite probabilities, integer partition
polynomials, wired boundary convention and the same two independent
indices. Prove the finite q=2 regularity and rational simple-root
properties, Edwards–Sokal identification of the plus-boundary spin
observable, the infinite-volume correspondence, and the coupling transport
K=-log(1-p)/2. Only then combine both physical slices with the existing
`ExternalSliceMatches` adapter. Do not extrapolate the integer-q proof to
general real q. The external repository's existing rational-enclosure task
is a separate specification; an exact analytic representation does not by
itself yield certified numerical bounds or an upstream accepted Lean proof.

**Development priority:** A01 → A02 → A03, then P01. Work on the actual
polynomial and physical finite-box measure; leave the square-loop and GP4
numerical approximants, diagonal sharpness, and external numerical
submission out of this proof path.
