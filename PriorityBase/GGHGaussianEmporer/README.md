# Gaussian combinations and Emporer transfer

The target `+GGHGaussianEmporer.main:leanArts` checks the conditional
fixed-law reduction for WX01. It uses the same Lean 4.33.0 and in-tree
NativeMathlib433 dependency as the neighboring Emporer package.

## Statement

Let D m denote survival past the positive integer m+1. Use one fixed
finite measure on initial data. In the intended specialization it is the
chosen full-support Gaussian probability. Under the moment and rotation
hypotheses, `GGHGaussianEmporer.main` equates almost-everywhere survival
on every such window with the following condition for each m.

For every ε > 0 and index K there is an integer k ≥ max(1,K) with
k V(m,k) < ε. The response V is the limiting second moment of the
eight-corner difference, formed by resampling inputs 1 and 2 and
rotating input 3 through π/(2k). The binary endpoint is the event that
all three inputs survive but their mixture (2a+2b−c)/3 fails.

## Proof map

| Source | Scope |
| --- | --- |
| Spine/Algebra | BX09 contrast identity and variance coefficients, BX12 finite masked triad symmetrization, exact d=2 cancellation, mask inequalities |
| Spine/Cutoff | BX10–BX14 logarithmic scalar estimate, gates, saturation, error bound, binary convergence and iterated expectation limits |
| Spine/Rotation | BX15–BX17 cancellation of pair functions, integer variation and integrated telescope |
| Spine/Dyadic | BX16 geometric kernel and transfer from normalized Hermite block decay |
| Spine/Mass | BX15–BX17 propagation of conditional support bounds, quartic and linear estimates, equivalence and block implication |
| Spine/Observation | Fixed-angle dominated convergence from signed statistics to the mixed second moment |
| main | Single-window identification, countable-horizon equivalence and conditional block criterion |

## Explicit inputs

* `Cutoff.Data` carries the gates, normalization, saturation and discarded
  transfer estimate. The PDE bootstrap, continuous Fourier realization,
  shell counting and stopped-energy formula need separate analytic proofs.
* `Mass` uses the Gaussian combination bound, contraction, three support
  inequalities and the eight-corner second moment bound. The optional
  linear estimate takes the small-mass bound from (41) separately.
* `Rotation.Law` identifies binary corners, their endpoint moment and
  equal step moments. The arbitrary measure inputs still need the
  concrete Gaussian construction. The theorem `window` explicitly
  matches the first rotated step to the sampled cutoff events.
* `Dyadic.MehlerBound` specifies the block expansion and its per-block
  majorant. Theorem `from_blocks` takes the decay of the normalized
  blocks as a separate hypothesis. This is the outstanding WX01 estimate
  in higher dimensions.

The scalar proofs do not establish physical regularity or identify the
selected GGH witness family in WX02. The spatial and Gaussian limits
have a prescribed order. No step exchanges their indices.
