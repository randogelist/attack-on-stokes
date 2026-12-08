# Fourierman analytic primitives identity atlas

**Branch:** `main`  
**Classification:** `STATIC_FOURIERMAN_PRIMITIVE_IDENTITY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** exact primitive and quantitative Lean sources are present.
They support the finite-budget endpoint atlas but do not by themselves establish
finite budget for every Navier–Stokes front. No request-bound native work pass
for the current combined primitive package is asserted here.

Primary sources:

```text
PriorityBase/CanonicalIdentities/PriorityIdentities/FiniteAxisOrder.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/H1SectorPartition.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/PeriodicH1Sectors.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/PhasePower.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanHeat.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanWholeSpace.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanLattice.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanRestart.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanDyadic.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanPressure.lean
PriorityBase/CanonicalIdentities/PriorityIdentities/FouriermanReality.lean
```

This atlas records the exact analytic machinery beneath the higher continuation
capstones:

```text
canonical finite-axis sorting and measurable sector partitions;
exact H1 Pythagoras on Euclidean and periodic frequency space;
relative-phase and cross-spectrum invariance;
sharp beta-kernel and heat-convolution constants;
whole-space and lattice weighted heat estimates;
continuous bilinear L1 mild operator and unique contraction restart;
explicit reciprocal-square restart time;
dyadic lower bounds forced by short restarts;
pressure reconstruction and conservative momentum splitting;
Hermitian preservation and real physical readout.
```

---

## 1. Canonical finite-axis ordering

For a total Boolean comparator on `Fin d`, define the sorted complete axis list
and its mutually inverse coordinate maps:

```lean
FiniteAxisOrder.axisAt
FiniteAxisOrder.rank.
```

The exact inverse laws are:

```lean
rank_axisAt:
  rank(axisAt(i)) = i;

axisAt_rank:
  axisAt(rank(a)) = a.
```

Under transitivity and totality, the sorted enumeration is ordered. Under
antisymmetry, it is the unique injective, surjective ordered enumeration:

```lean
FiniteAxisOrder.ordered
FiniteAxisOrder.unique.
```

This is the deterministic tie-handling substrate for all coordinate-order
frequency sectors. It prevents boundary frequencies from belonging to several
sectors or to none.

---

## 2. Measurable coordinate-order sector partition

For `x : Fin d -> Real`, `sectorIndex x` orders coordinates by decreasing
absolute magnitude and breaks ties by increasing axis index.

Its exact characterization is:

```lean
H1SectorPartition.sectorIndex_eq_iff.
```

The label is even and has a fixed zero value:

```lean
sectorIndex_neg:
  sectorIndex(-x) = sectorIndex(x);

sectorIndex_zero:
  sectorIndex(0) = identity permutation.
```

Every sector is measurable whenever the coordinate functions are measurable:

```lean
measurableSet_sector.
```

The sectors partition integration exactly:

```lean
sum_sector_integral:
  sum over permutations of the integral on that sector
  = the full integral.
```

For actual L2 classes, squared norm equals the integral of the squared
pointwise norm, and any family agreeing almost everywhere with the sector
restrictions satisfies exact Pythagoras:

```lean
norm_sq_eq_integral
sum_norm_sector_sq_of_ae.
```

These are finite measurable-partition identities. They do not select a sector
with a nonlinear estimate.

---

## 3. Periodic physical H1 sectors

`PeriodicH1Sectors.IsH1Sigma` encodes actual periodic Haar-L2 velocity and
first-derivative components by:

```text
Hermitian symmetry;
exact Fourier derivative symbols;
Fourier transversality.
```

The velocity components are real in physical L2:

```lean
PeriodicH1Sectors.velocity_real.
```

Every even frequency partition preserves:

```text
reality;
the derivative graph;
divergence freedom.
```

The canonical lattice label uses the same magnitude order and boundary
convention as the Euclidean sector partition. It is even:

```lean
latticeLabel_even.
```

Therefore the physical periodic projections satisfy:

```lean
PeriodicH1Sectors.sum_norm_sector_sq:
  sum_pi ||sector_pi(u)||_H1^2 = ||u||_H1^2.
```

This is an exact inhomogeneous H1 decomposition in every finite dimension.

---

## 4. Relative phase and measured cross-spectrum

For complex-linear measurements `P,Q` and phases `a,b`:

```lean
PhasePower.projected_inner_smul_smul:
  <P(a u), Q(b v)>
    = conj(a) b <P u, Q v>.
```

A common unit phase therefore preserves the measured cross-spectrum exactly:

```lean
PhasePower.projected_inner_smul.
```

The corresponding power law is:

```lean
PhasePower.projected_power_smul.
```

This identifies the precise information retained and discarded by a scalar
Fourier phase: common-phase powers and cross spectra are invariant, while a
relative phase remains visible through `conj(a)b`.

---

## 5. Exact beta-kernel mass

The two endpoint singularities in the weighted Fourier L1 iteration have exact
mass `pi` on every positive time interval:

```lean
fourierman_bilinear_time_kernel:
  integral_0^t r^(-1/2) (t-r)^(-1/2) dr = pi.
```

The theorem also proves interval integrability. This is the exact beta-integral
constant behind the contraction estimate; it is not an unspecified generic
convolution constant.

---

## 6. Heat compensates one derivative

For `b>0` and real frequency radius `x`:

```lean
fourierman_heat_derivative_bound:
  exp(-b x^2) x <= 1/sqrt(b).
```

Using the actual Leray projection and differentiated convolution,

```lean
fourierman_projected_heat_convolution_L1
```

proves:

```text
L1 integrability of the projected heat-convection output;
output L1 norm <= b^(-1/2) ||f||_1 ||g||_1.
```

After time integration, inputs bounded by
`M r^(-1/4)` and `N r^(-1/4)` give:

```lean
fourierman_duhamel_fourierL1:
  ||Duhamel_t(f,g)||_1 <= pi M N / sqrt(nu),
```

uniformly in the chosen positive restart time. This is the quantitative
bilinear estimate used by the fixed-point restart.

---

## 7. Exact whole-space Fourier normalization

For a physical whole-space H1 slice in dimension three:

```lean
wholeSpaceThree_enstrophy_eq_fourier_lintegral
```

identifies physical enstrophy with the dimensional weighted Fourier integral,
including the exact `4*pi^2` derivative normalization.

Squaring the spatial quantity before integrating in time preserves the exact
normalization:

```lean
wholeSpaceThree_enstrophy_time_budget.
```

The source also proves the whole-space Sobolev and approximation substrate:

```lean
wholeSpaceThree_compactSupport_L6
wholeSpaceThree_L6_of_compact_approximation
wholeSpaceThree_cutoff_approximation
wholeSpaceThree_cutoff_fderiv_bound
wholeSpaceThree_cutoff_velocity_fderiv_bound
wholeSpaceThree_cutoff_velocity_eLpNorm_bound.
```

These theorems justify passing the compact-support Sobolev estimate to physical
H1 fields through controlled expanding cutoffs.

Finally:

```lean
fourierman_euclidean_heat_fourierL1
```

turns the dimensional weighted L2 Fourier budget into an integrable heat-damped
Fourier amplitude with the quarter-power time loss required by the restart
space.

---

## 8. Lattice heat geometry

Let the lattice box contain all integer frequencies whose coordinates lie
between `-n` and `n`.

The outer shell cardinality has the all-dimensional bound:

```lean
fourierman_lattice_shell_card:
  card(shell_n)
    <= 2 d 3^(d-1) (n+1)^(d-1).
```

Summing the nonzero lattice heat weight over all frequencies gives:

```lean
fourierman_lattice_heat_mass.
```

For a mean-zero periodic amplitude with finite dimensional weighted square
budget:

```lean
fourierman_periodic_heat_fourierL1
```

proves absolute summability of the heat-damped Fourier series and the explicit
quarter-power heat bound. This is the discrete counterpart of the whole-space
radial Gaussian estimate.

---

## 9. Actual continuous bilinear operator on L1 classes

The projected heat convolution is bundled as a continuous bilinear map on
actual L1 equivalence classes:

```lean
fouriermanHeatL1Bilinear.
```

Its representative agrees almost everywhere with the explicit convolution:

```lean
fourierman_heatL1Bilinear_ae.
```

The operator norm satisfies:

```lean
fourierman_heatL1Bilinear_norm_le:
  ||B_b|| <= b^(-1/2).
```

Away from zero heat lag, the operator is quantitatively Lipschitz in the heat
parameter:

```lean
fourierman_heatL1Bilinear_lipschitz.
```

Consequently:

```lean
fourierman_heatL1Bilinear_continuous.
```

This gives a genuine continuous operator-valued mild kernel rather than only a
pointwise convolution formula.

---

## 10. Unique contraction-ball mild restart

A Fourierman path stores `t^(1/4)` times the Fourier L1 state on a positive
restart interval. For a free path `A` inside the quantitative ball, the theorem

```lean
fourierman_mild_path_existsUnique
```

constructs the unique path `U` in the doubled ball satisfying the projected
quadratic mild equation.

`FouriermanRestarts` packages:

```text
the actual free heat path;
the unique nonlinear fixed point;
quantitative norm bounds;
the fixed-point equation.
```

For positive viscosity, positive domain constant, and nonzero slice budget,
the constructed restart length is exactly:

```lean
fourierman_restart_time_eq:
  h = nu^3 / (128*pi^3*C^2*Q^2).
```

The whole-space and lattice constructors are:

```lean
fourierman_euclidean_restart
fourierman_periodic_restart.
```

They consume the corresponding weighted heat estimates and construct actual
measured mild restarts. The formula is an explicit local existence scale; it
does not show that the slice budget remains bounded along every front.

---

## 11. Dyadic budget lower bound

If the restart produced from a slice remains shorter than the remaining
physical time, the slice budget must satisfy a reciprocal-time lower bound:

```lean
fourierman_slice_budget_lower_of_restart_bound.
```

On one terminal dyadic window, if every restart remains inside the old front,
then the squared Fourier budget on that window has a fixed positive lower
bound:

```lean
fourierman_dyadic_budget_lower_of_restart_bound:
  nu^3/(128*pi^3*C^2) * log 2
    <= integral_window Q(t)^2 dt.
```

This is the quantitative mechanism behind the contradiction between finite
terminal budget and uniformly short restart intervals. The theorem supplies a
lower bound under the short-restart hypothesis; it does not assert that a
finite terminal front exists.

---

## 12. Pressure amplitude and conservative splitting

The scalar pressure amplitude is the order-zero Fourier contraction:

```lean
fouriermanPressureAmplitude.
```

At zero wavevector it vanishes:

```lean
fourierman_pressure_zero_mode.
```

Its Wiener norm is bounded by the product of the velocity Wiener norms:

```lean
fourierman_pressure_L1.
```

Every nonnegative submultiplicative frequency weight passes through the same
pressure contraction:

```lean
fourierman_pressure_weighted.
```

At each positive heat lag, projected convection decomposes exactly into bare
convection plus the Fourier gradient of that pressure:

```lean
fourierman_convection_pressure_split.
```

For the actual nonlinear restart:

```lean
fourierman_restart_pressure_momentum
```

simultaneously supplies:

```text
solenoidal projection of the restart;
pressure integrability and its quantitative L1 bound;
the conservative convection-pressure identity at every positive elapsed time.
```

Physical pressure readout is supplied in both domains:

```lean
fourierman_euclidean_pressure_readout
fourierman_periodic_pressure_readout.
```

The whole-space gauge fixes pressure at the origin. The periodic gauge fixes
its Haar mean.

---

## 13. Hermitian preservation and real readout

Componentwise complex conjugation is represented by the real-linear isometry
`fouriermanConj`.

If the initial Fourier datum is Hermitian, uniqueness of the nonlinear fixed
point forces the entire quantitative restart to remain Hermitian:

```lean
fourierman_restart_hermitian.
```

The pressure amplitude has the matching symmetry:

```lean
fourierman_pressure_hermitian.
```

Therefore the physical restart readouts are real in both domains:

```lean
fourierman_euclidean_real_restart
fourierman_torus_real_restart.
```

These theorems close the complex-to-real reconstruction seam for the selected
restart. They do not add a new existence theorem beyond the quantitative mild
restart already constructed.

---

## 14. Dependency chain

The primitive construction can be read as:

```text
sector sorting and measurable partition
        |
weighted Fourier budget and exact heat constants
        |
continuous projected L1 bilinear kernel
        |
unique contraction-ball mild restart
        |
explicit reciprocal-square restart time
        |
pressure splitting + Hermitian preservation
        |
real solenoidal physical velocity and normalized pressure
        |
finite-budget endpoint continuation after physical matching.
```

The final matching of the restart to a supplied physical front and the proof of
finite terminal budget belong to the higher endpoint layer, not to the
primitive package.

---

## 15. Strength classification

| Object | Class | Boundary |
|---|---|---|
| finite-axis order and inverse ranks | `EXACT` | Finite combinatorial substrate. |
| measurable sector partition | `EXACT` | No nonlinear estimate. |
| Euclidean/periodic H1 Pythagoras | `EXACT` | Linear decomposition only. |
| relative-phase cross-spectrum law | `EXACT` | Common phase is required for invariance. |
| beta-kernel mass `pi` | `EXACT` analytic identity | Positive finite interval. |
| projected heat-convolution bound | `EXACT` / quantitative | Requires L1 inputs. |
| whole-space/lattice heat estimates | `EXACT` / quantitative | Require the displayed weighted square budget. |
| operator-valued heat kernel continuity | `EXACT` | Restricted to positive heat lag. |
| unique mild restart | `EXACT` local fixed-point theorem | Requires the contraction smallness condition. |
| reciprocal-square restart scale | `EXACT` | Does not bound the slice budget. |
| dyadic budget lower bound | `EXACT` implication | Assumes all restarts remain short. |
| pressure decomposition | `EXACT` | Applies to the selected Fourier orbit. |
| Hermitian and real reconstruction | `EXACT` | Applies to Hermitian initial data. |
| universal endpoint continuation | not supplied | Requires finite budget and physical matching. |

---

## 16. Evidence boundary

The named source files are present on current `main`. Embedded `#print axioms`
commands, source registration, and theorem declarations are not request-bound
native evidence.

No assistant-local Lean, Lake, kernel audit, hashing, worker assignment, status
polling, final certification, database admission, or theorem-binary publication
was performed for this atlas. No unconditional global-regularity claim follows
from these primitive identities alone.