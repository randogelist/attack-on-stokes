# PCD analytical source supply

Recovered from the PCD research project on 2026-12-24. This is a source-only
donor area alongside the existing `ISING_CRITICALITY` git submodule,
pinned at `ba79cd935b51c0025c06fd683ff482b6a984bb25`. The gitlink and
existing Ising-matching Lake roots are unchanged.

Each directory preserves the original relative Lean module paths, source
text and selected scope/provenance notes. They are separate source snapshots,
not one combined Lean library: shared module names (including Main and
PCD.Q3Defs) must not be put on the same Lean search path. Runner scripts,
executables, numeric tools and machine-specific logs are deliberately omitted.
Original archive validation receipts are historical, not a new CI result.

| Recovered donor | Lean files (including entry/build files) | Use / status |
|---|---:|---|
| [PCD_INTEGER_FK_FOUR_FILES_v0_3_0_RUNNER_FIX3](PCD_INTEGER_FK_FOUR_FILES_v0_3_0_RUNNER_FIX3/) | 17 | Concrete integer-q FK boxes, exact polynomial evaluations and conditional diagonal limit. FIX3 status says new proofs not compiled in authoring environment. |
| [PCD_FK_Q123_FOUR_MODULES_v0_3_0_SOURCE](PCD_FK_Q123_FOUR_MODULES_v0_3_0_SOURCE/) | 17 | Earlier generic finite-FK interface and conditional identification. Source donor, not a newly checked build. |
| [PCD_Q123_SQUARELOOP_CONVERGENCE_LEAN_v0_3_0](PCD_Q123_SQUARELOOP_CONVERGENCE_LEAN_v0_3_0/) | 48 | Formula enclosures, convergence and conditional correction transfer. Included validation notes report historic Lean 4.33.0 PASS. |
| [PCD_SIEGEL_R1_50_DIGITS_LEAN_v0_1_0](PCD_SIEGEL_R1_50_DIGITS_LEAN_v0_1_0/) | 5 | Finite six-bond endpoint R=1,d=3,q=2, with exact root/enclosure and historical Lean 4.33.0 PASS. Not a general G-function proof. |

## Analytical attachment index (B-tier, source-based)

1. **Finite FK probability and polynomial.** Integer FK:
   `PCD.IntegerFK.W`, `ZPoly`, `CPoly`, `rootPoly`,
   `weightPoly_eval`, `ZPoly_eval`, `CPoly_eval`, `rootPoly_eval`.
   Earlier generic FK: `PCD.FK.FiniteFK`, `partitionPolynomial`,
   `connectionPolynomial`, `rootPolynomial`, `contracted_root_equiv`.
   These support a comparison with the q=1 concrete bond realization
   in [BondRationalPolynomial](../Spine/BondRationalPolynomial.lean):
   `BOND_C_POLYNOMIAL_EVAL`, `BOND_Z_POLYNOMIAL_EVAL`,
   `BOND_F_POLYNOMIAL_EVAL`, `BOND_RATIONAL_POLYNOMIAL_ROOT`.
   The donor uses probability-coordinate polynomials; the local q=1
   polynomial uses activity v=p/(1-p). A coordinate/graph identity is
   needed, not definitional equality.

2. **Finite root and the analytical G-germ.** The pinned submodule's
   [Siegel–G derivation](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/docs/siegel-g.md)
   specifies F_R(v)=(R+1)C_R(v)-Z_R(v) and
   F_R(Phi_R,u(z))=(1-z)F_R(u), Phi_R,u(0)=u, Phi_R,u(1)=v_R.
   Local [BondBernoulliDerivative](../Spine/BondBernoulliDerivative.lean)
   contains `BOND_DERIVATIVE_POS` source; combine with activity
   factorization and root realization to obtain the simple-root premise.
   That combination and general inverse-series realization are not claimed
   compiled here. Formal rational coefficients, algebraicity, exponential
   denominator and coefficient growth, D-finiteness, and convergence at
   z=1 remain the general Siegel–G formalization target.
   The R=1 package supplies `PCD.SiegelEndpoint.endpoint_spec`,
   `endpoint_unique`, `sixBondProbability_endpoint`, and
   `endpoint_50_decimal_certificate` for the one finite specialization.
   Use it as a regression check, not as evidence for the general limit.

3. **Infinite-volume receiver.** Integer FK: `PCD.IntegerFK.pc_seq_converges`
   and `pc_inf_eq_pc_theo (hf : FiniteFKFacts d q) (hs : FKSharpnessFacts d q)`.
   Generic FK: `PCD.FK.pcInf_eq_pcTheo` and `pcInf_eq_pcTheo_from_FKBox`.
   The upstream [Identification.lean](https://github.com/randogelist/ISING_CRITICALITY/blob/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean)
   contains `finiteRoots_tendsto_pcInf`, `concreteWiredRoots_tendsto`,
   `canonicalWiredRoots_tendsto`.
   Both approaches need physical finite-FK/monotonicity and sharpness
   inputs; neither proves them merely by using a critical-infimum definition.
   **Index caution:** IntegerFK radius(n)=n+2 and resolution(n)=n+2;
   the current ordered-root spine uses radius n+1 and level 1/(n+2).
   The sequences must be compared by their separate convergence theorems
   or an additional comparison, not equated term by term.

4. **Remote slice receiver.** [main.lean](../main.lean):
   `PC_CRITICAL_THRESHOLD`, `ENDPOINT_SLICE_MATCHES`,
   `EXTERNAL_ENDPOINT_SLICE_MATCHES`.
   Local [OrderedRootCapstone](../Spine/OrderedRootCapstone.lean) contains
   `ORDERED_ROOT_IDENTIFICATION` and
   `PC_ORDERED_SOLUTION_FULFILLS_SLICES`.
   Match the d=3, q=1 bond slice and d=3, q=2 Ising slice via physical
   identification and K=-log(1-p)/2. No external submission / closure.

5. **Separate correction route.** Q123 archive:
   `PCD.Q123_MODEL_CONVERGENT_ENCLOSURES`,
   `q12_target_interval_of_identification_and_tail`,
   `q12_target_converges_of_identification_and_vanishing_tail`.
   Formula Taylor enclosures are not convergence of the physical FK roots.
   This route requires independent physical correction identification and
   tail estimates. GP4 and square-loop are distinct approximants.

## Priority for a follow-on CI request

A. Prove a finite simple-root and algebraic inverse-series interface using the
actual FK polynomial, with an endpoint evaluation at z=1. The source-level
G-function construction must not be replaced by a hypothesis pretending
the classification is already proved.

B. Transport the concrete FK diagonal sequence to the common physical
critical infimum with the necessary sharpness inputs. Only then attach
to the remote analytic slice receiver. Retain the distinction between
finite certificates and infinite-volume identification.

This source supply does not modify dependencies, register an active Lake
target, run Lean or claim an unconditional result.

## Current analytical attachment

[PCD ordered remote PreLean](PCD_ORDERED_REMOTE_PRELEAN.md) bridges the recovered finite FK architecture to an independent volume/level construction and the existing remote bond receiver. It is an opt-in source target, not a fresh CI receipt.

## Physical pc(3,1) spine

[Seven-module physical spine and conditional admission](PCD_PHYSICAL_SPINE.md) are now available as the opt-in `PCDPhysicalSpine` target. New source is PreLean pending native verification.
