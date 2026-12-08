# Priority Fourier geometry and finite-budget endpoint identity atlas

**Branch:** `main`  
**Classification:** `STATIC_PRIORITY_PDE_IDENTITY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** exact and conditional Lean sources are identified below.
This register does not infer a current native work pass for the composite
Fourierman endpoint modules and does not promote finite-budget continuation to
unconditional global regularity.

Primary sources:

```text
PriorityBase/CanonicalIdentities/PriorityIdentities/MaximalClassicalFront.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/SafeH1Restart.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/DimensionalH1Sectors.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/EuclideanH1Sectors.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/CanonicalEnstrophy.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FourierPhasePower.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/HelicalPower.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/HelicalCrossSpectrum.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanEndpoint.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanUniformTrace.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanPhysicalEvolution.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanPointwiseEndpoint.lean
PriorityBase/CanonicalIdentities/XRegular.lean
```

This atlas separates four levels:

```text
finite-dimensional or modewise exact identities;
local or finite-window existence and restart identities;
finite-budget continuation of one supplied physical front;
universal regularity or cross-domain closure, which is not supplied here.
```

---

## 1. Maximal classical front for smooth periodic data

For every positive viscosity and every smooth mean-zero solenoidal periodic
datum, the native Weak Fourierman package supplies a maximal classical front:

```lean
MethbokeAddon.WeakFouriermanB
  .smooth_datum_maximal_classical_front_exists.
```

The output is a lifetime `Tmax`, velocity, pressure, and a
`MaximalClassicalFront` witness.

This is a maximal-front existence theorem. It does not assert that `Tmax=top`.
The distinction is essential because the action and Fourierman identities below
locate the exact analytical boundary at the front lifetime.

---

## 2. Safe H1 restart on the original whole-space weak path

For a nonzero finite-energy whole-space datum, a Leray–Hopf path, positive
viscosity, and a positive calibration parameter `S`, the theorem

```lean
MethbokeAddon.QuasiFeffermanA.LerayHopf.exists_safe_h1_restart
```

constructs a positive-time H1 restart on that same path.

The restart package retains:

```text
the exact original velocity trace;
the exact weak gradient trace;
a calibrated small velocity–gradient product;
a translated Leray–Hopf path;
a positive local mild window from the restart datum.
```

The related source also contains exact finite-test relative-energy and forcing
identities. These are comparison infrastructure. The remaining all-data
weak–strong uniqueness step is not silently included in restart existence.

---

## 3. Coordinate-order H1 sector partition in every dimension

For either Euclidean space or the unit torus and every finite dimension `d`,
coordinate magnitudes determine one permutation of the axes. Ties are resolved
by the fixed finite-axis order, so the sectors form an actual partition rather
than an overlapping cover.

The common theorem is:

```lean
PriorityIdentities.DimensionalH1Sectors.sum_norm_sector_sq.
```

It states:

```text
sum over all p in Perm(Fin d)
  ||sector_p(u)||_H1^2
= ||u||_H1^2.
```

On Euclidean space the physical construction:

```text
restricts the true L2 Fourier transform to an even measurable sector;
preserves Hermitian symmetry and therefore reality;
preserves Fourier transversality and therefore divergence freedom;
returns to physical space by inverse Fourier transform.
```

The exact Euclidean endpoints are:

```lean
EuclideanH1Sectors.sum_sector_normSq
EuclideanH1Sectors.sum_norm_sector_sq.
```

In dimension three this recovers the six coordinate-order sectors, including
all boundary ties. The identity decomposes the H1 norm; it does not prove that
one selected sector controls a nonlinear solution without an additional
estimate.

---

## 4. Canonical cutoff enstrophy on preterminal intervals

For a smooth periodic datum and a supplied classical front on `[0,S)`, every
strictly shorter interval `[0,T]` has an eventually uniform bound on the
canonical Galerkin enstrophy:

```lean
MethbokeAddon.EhrenfestObstruction
  .initial_front_eventual_canonical_enstrophy_bound.
```

The quantifiers are:

```text
T<S
-> exists C,
   eventually in cutoff n,
   for every t in [0,T],
   canonicalEnstrophy(n,t) <= C.
```

This is an interior comparison theorem. It does not give a cutoff-uniform bound
at a finite terminal time and does not exclude terminal blow-up by itself.

---

## 5. Universal Fourier phase-power identity

For every complex-linear observable `P`, every phase angle, and every Fourier
coefficient `z`:

```lean
PriorityBase.FourierPhasePower.projectedPower:
  ||P(phase(theta) * z)||^2 = ||P z||^2.
```

This pointwise identity is lifted to both physical domains.

### Periodic form

An arbitrary lattice phase is applied to the complete torus Fourier basis:

```lean
periodicCoeff_phaseSlice
periodic_projectedPower.
```

Odd lattice phases preserve the real physical subspace:

```lean
periodicPhaseSlice_real.
```

### Euclidean form

A smooth compactly supported angle defines a temperate Fourier multiplier:

```lean
phase_hasTemperateGrowth.
```

Fourier inversion yields a physical Schwartz field and:

```lean
euclideanFourier_phaseSlice
euclidean_projectedPower.
```

### Helical specialization

In three dimensions the native curl polarizations give:

```lean
periodic_helicalPower
real_helicalPower
MethbokeAddon.FDSNR3.phaseSlice_helicalPower.
```

The same scalar phase preserves mixed helical cross spectra:

```lean
PriorityBase.PhasePower.helical_crossSpectrum.
```

These are exact modewise gauge identities. They preserve polarization power;
they do not preserve arbitrary nonlinear phase correlations or prove a PDE
solution invariant under the phase transformation.

---

## 6. Action–lifetime identity on the unit three-torus

For the native spherical Galerkin density and a supplied maximal classical
front, `T3_ACTION_COMPARISON` identifies the Galerkin action with the physical
front lifetime.

The exact endpoint identities are:

```lean
T3_ACTION_FINITE_IFF_BEFORE:
  actionLimit(T) < top
    <-> ofReal(T) < lifetime;

T3_ACTION_TOP_IFF_AT_OR_AFTER:
  actionLimit(T) = top
    <-> lifetime <= ofReal(T);

T3_ACTION_EVENTUALLY_EXCEEDS:
  at or after the lifetime, every finite budget is eventually exceeded.
```

The borderline time equal to a finite lifetime lies on the divergent side.

The domain identity is:

```lean
T3_X_EQ_REGULAR:
  torusX(nu) = {smooth data globally regular at viscosity nu}.
```

At the calibrated QFB time one obtains the single-window forms:

```lean
T3_QFB_ACTION_IFF_REGULAR
T3_MEM_X_IFF_QFB_ACTION.
```

The theorem `T3_GLOBAL_PAIR_UNIQUE` gives uniqueness of two global smooth
velocity/pressure pairs on nonnegative physical times in the native pressure
gauge.

These are exact conditional identities for the native front and action. They do
not prove finite action for every smooth datum.

---

## 7. Fourierman squared time budget

For a frequency amplitude `f(t,xi)` and nonnegative spectral weight `w(xi)`,
define

```text
B_cap(f)
  = integral_0^cap
      [ integral w(xi) |f(t,xi)|^2 dmu(xi) ]^2 dt.
```

The spatial integral is squared **before** time integration. This order is part
of the theorem and must not be replaced by an integral of pointwise fourth
powers.

The source definition is:

```lean
Mejor.Fourierman.fouriermanTimeBudget.
```

---

## 8. Finite budget forces a late restart crossing the old endpoint

The scalar theorem

```lean
fourierman_late_restart_slice
```

states that a finite squared time budget supplies good slices arbitrarily near
the right endpoint whose native restart time exceeds any prescribed multiple
of the remaining interval.

The measured domain specializations are:

```lean
fourierman_euclidean_restart_past_endpoint
fourierman_periodic_restart_past_endpoint.
```

For the Euclidean theorem the weight is `|xi|^(d-1)`. For the periodic theorem
it is the corresponding nonzero lattice weight and the mean-zero condition is
retained.

The output is an actual measured Fourier fixed point on a time interval that
crosses the old cap. It is not yet a statement that this fixed point equals the
supplied physical front on the whole overlap.

---

## 9. Matching compact physical subwindows

A `FouriermanRestarts` witness supplies a unique fixed point in the Fourier
path ball. If every compact physical subwindow is represented by some fixed
point with the same free path and the same bounds, uniqueness identifies all of
them with the single full restart:

```lean
fourierman_match_compact_subwindows.
```

The bundled predicate

```lean
FouriermanMatchedRestart
```

therefore contains:

```text
one free path A;
one nonlinear path U;
uniform path bounds;
the fixed-point equation;
physical readout agreement at every elapsed time before the old endpoint.
```

The match is a substantive hypothesis or conclusion of the preceding physical
front comparison modules. A free Fourier fixed point without this match does
not continue the original velocity.

---

## 10. Uniform endpoint trace

The unweighted restart is continuous on positive elapsed times:

```lean
fourierman_unweight_continuousOn.
```

The periodic Wiener synthesis is a bounded linear map into continuous periodic
fields. The Euclidean inverse Fourier transform is treated similarly.

The physical endpoint packages are:

```lean
fourierman_euclidean_uniform_trace
fourierman_periodic_uniform_trace.
```

They produce a velocity extension continuous in the spatial sup norm on an
interval containing the old endpoint. The original velocity converges to the
same trace uniformly in space from the left.

`FouriermanUniformTrace` further proves:

```lean
FouriermanUniformTrace.tendsto_apply;
FouriermanUniformTrace.energy_bound;
FouriermanUniformTrace.test_limit;
FouriermanUniformTrace.test_zero.
```

Consequently kinetic-energy bounds and integrable weak-test identities pass to
the actual endpoint trace. This is stronger than pointwise convergence but is
still attached to the matched finite-budget restart.

---

## 11. Conservative momentum rate and physical time derivative

The frequency-space momentum rate is the heat term minus bare convection and
the normalized pressure component:

```lean
fouriermanMomentumRate.
```

The exact split

```lean
fourierman_bare_pressure_split
```

identifies projected bare convection with the conservative convection plus the
same pressure amplitude used in physical readout.

The physical synthesis theorems are:

```lean
fourierman_euclidean_physical_evolution
fourierman_periodic_physical_evolution.
```

They prove differentiability in the spatial sup norm on the restart interval,
with the synthesized conservative momentum amplitude as derivative.

The regular endpoint forms:

```lean
fourierman_euclidean_regular_endpoint
fourierman_periodic_regular_endpoint
```

combine:

```text
uniform endpoint trace;
continuous physical time derivative;
spatial smoothness of velocity;
spatial smoothness of normalized pressure;
one reconstructed Fourier orbit across the old cap.
```

---

## 12. Pointwise momentum and pressure uniqueness

`FouriermanPointwiseMomentum` is the ordinary unforced pointwise momentum and
incompressibility system on Euclidean coordinates or the real cover of the
torus.

If two differentiable pressure fields accompany the same velocity and
acceleration, their difference is spatially constant:

```lean
FouriermanPointwiseMomentum.pressure_constant.
```

After imposing the registered pressure normalization, overlap fixes the
pressure exactly:

```lean
fourierman_pointwise_pressure_overlap.
```

The reconstructed endpoint theorems are:

```lean
fourierman_euclidean_pointwise_endpoint
fourierman_periodic_pointwise_endpoint.
```

They prove that the matched continuation solves the ordinary pointwise NSE at
all interior restart times, including the former cap, with origin-normalized
whole-space pressure or Haar-mean-zero periodic pressure.

---

## 13. Finite-budget pointwise continuation of the supplied front

The capstone finite-budget statements are:

```lean
fourierman_euclidean_finite_budget_pointwise
fourierman_periodic_finite_budget_pointwise.
```

Under their displayed physical-front hypotheses and a finite Fourierman time
budget, there exists a late slice `s<cap` and a restart length `h` with

```text
2*(cap-s) < h,
```

such that the same physical velocity has a uniform, smooth, pointwise NSE
continuation across the former cap.

This is the strongest closure in this atlas. Its boundary is exact:

```text
finite budget is an input;
the supplied preterminal front and its Fourier/resolvent identities are inputs;
the theorem continues that same velocity through the cap;
it does not prove that every possible front has finite budget.
```

Thus the theorem is a continuation criterion, not an unconditional resolution
of three-dimensional NSE.

---

## 14. Strength classification

| Object | Class | Boundary |
|---|---|---|
| maximal classical front existence | `EXACT` local/maximal theorem | Lifetime may be finite. |
| safe H1 restart | `EXACT` pathwise theorem | Does not by itself prove global weak–strong uniqueness. |
| dimensional H1 sector norm identity | `EXACT` | Norm decomposition, not nonlinear control. |
| Fourier/helical phase-power laws | `EXACT` | Modewise polarization invariance only. |
| canonical enstrophy interior bound | `LIMIT` / comparison | Strictly preterminal interval. |
| action finite iff before lifetime | `EQUIV` | Relative to the native maximal front. |
| late restart from finite budget | `LIMIT` | Finite budget is a substantive premise. |
| matched-restart consolidation | `EXACT` uniqueness consequence | Requires physical subwindow matching. |
| uniform endpoint trace | `LIMIT` | Requires matched restart. |
| physical derivative and pressure split | `EXACT` / `LIMIT` | Applies to the reconstructed orbit. |
| finite-budget pointwise continuation | `RECEIVER` / continuation theorem | Does not establish budget finiteness universally. |

---

## 15. Evidence boundary

The named files are present on current `main` and the pointwise endpoint module
is registered in the `PriorityBase/CanonicalIdentities` Lake package. Source
registration and embedded `#print axioms` commands do not constitute a native
work pass.

During this static audit no request-bound native result was located for the
current composite files:

```text
FouriermanEndpoint;
FouriermanUniformTrace;
FouriermanPhysicalEvolution;
FouriermanPointwiseEndpoint.
```

No assistant-local Lean, Lake, kernel audit, hashing, worker assignment, status
polling, final certification, database admission, or theorem-binary publication
was performed.