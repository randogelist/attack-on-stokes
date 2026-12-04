# T3 Strong Measureman provider plan

**Canonical endpoint:** `MMSM-F` specialized to `d = 3` and the unit torus  
**Live source:** [`B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean`](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror.lean)  
**Status:** open

The old helper layout and links into `B-Tier-Major-Major` are retired. The
current finish line is an application of:

```lean
BTierLeanTreeMirror.MMSM.MMSM_of_routes
```

to the torus cell for every positive viscosity.

## Required providers

### T3-C · Cell and fixed law

Instantiate:

- the smooth mean-zero solenoidal periodic data space;
- the selected exact global GGH witness model and original trace;
- the ordinary global regularity set;
- one prescribed centered full-support Gaussian, fixed independently of
  viscosity, horizon, and certificate budget;
- measurability of the selected admitted trace image.

The generic one-file spine does not construct Gaussianity or full support.

### T3-N · Native exact-readout soundness

Construct a `NativeSpine` for the selected torus model. Its load-bearing output
is:

```lean
M.admitted ⊆ M.regular
```

Historical selected-family, restriction, and realization declarations may be
reused only after their current source paths and hypotheses are re-established.
Their old compile evidence does not certify this new application.

### T3-P · Full-mass provider

Produce:

```lean
CoverageRoute μ M
```

which is definitionally:

```lean
μ M.admitted = 1
```

Either provider route is sufficient.

#### Fixed-law action route

Apply `coverage_of_cutoffs` by proving, under the same fixed law:

1. physical nonregularity is detected by the countable cutoff-action events;
2. every such infinite-action event is null;
3. the regular-to-selected trace gap is null.

The unresolved fixed-law tail estimate historically called `SM-T08` remains
the principal analytical input. Its closure gives the historical goal
`SM-T09`.

#### Finite-window route

Apply `coverage_of_sections` or `coverage_of_realization` by proving:

1. finite certificate sections are measurable;
2. their masses exhaust one on every integer horizon;
3. the all-window trace image differs from the selected global trace image by
   a null set, or the two images are exactly equal.

This route is independent of the action route.

## Final assembly

For every `ν : RealViscosity`, supply:

```text
T3-C + T3-N + T3-P
```

and instantiate `MMSM_of_routes` at the torus case. The result must use the
prescribed law and original selected trace. A changing-law Measureman theorem,
a positive-mass sector, or cross-domain equivalence does not discharge the
fixed-law full-mass provider.

## Evidence boundary

Historical periodic declarations were checked at their historical source
commit. The consolidated one-file spine and this specialization have not
received a matching native E-worker pass. Keep `T3_STRONG_MEASUREMAN` open
until the current source, exact provider application, and final declaration
receive matching diagnostics and evidence.
