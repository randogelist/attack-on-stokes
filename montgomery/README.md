# Montgomery endpoint package

**Repository:** `randogelist/attack-on-stokes`  
**Branch:** `main`  
**Tier:** B-Tier  
**Canonical mathematical register:** [`B-Tier.txt`](B-Tier.txt)  
**Machine endpoint manifest:** [`ENDPOINTS.json`](ENDPOINTS.json)  
**Project-wide navigation:** [`../endpoints/README.md`](../endpoints/README.md)

This directory owns the current Montgomery endpoint semantics. Historical
Li_79--Li_120 sources under
`Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/` retain the detailed
derivations, receivers, and countermodels. They do not override this package's
current root classification.

The frozen repository goal remains `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`.
Montgomery is an auxiliary number-theory package and does not change that goal.

## Alternative ordinary two-obligation B-Tier register

[Montgomery M01/M02 — analytical and arithmetic prechains](MONTGOMERY_M01_M02_B-TIER.txt)
records a separate sufficient reduction of the ordinary maximal-PNT target:

- `M01_FIRST_HIT_EXPONENT`: actual zero-ordinate modular recurrence, with
  finite integer binomial/Fejer coefficient donors.
- `M02_RIESZ_SECANT`: sharp actual prime-product secant asymptotic, with an
  equivalent finite all-zero formulation.

The register derives ordinary RH and the sharp upper envelope from M02, and
the two lower extrema from M01 using positive smoothing and cubic transfer.
Both estimates remain open. Its new mathematical reductions are paper-level;
the historical native receipts retain their original scope. This is an
alternative B-Tier route, not a replacement of the canonical WA07
classification, a new certified endpoint, or a change to the frozen project goal.

## Targets

### Ordinary target

`MONTGOMERY_MAXIMAL_PNT` is the two-sided law

```text
limsup (psi(x)-x)/(sqrt(x)*(log log log x)^2) =  1/(2*pi)
liminf (psi(x)-x)/(sqrt(x)*(log log log x)^2) = -1/(2*pi).
```

The strongest ordinary specialization has one singular open semantic root:

```text
ORD-G  WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
```

Under RH, the same Gibbs/orbit pressure comparison is evaluated on two
canonical packet regimes:

```text
high-zero dyadic shells
  -> ORD-U  AX_MONTGOMERY_UNIFORM_BOUNDARY

low-zero positive-face packet
  -> ORD-R  AX_ORDINARY_ONE_FACE_RECURRENCE
  -> ORDINARY_CUBIC_SIGN_TRANSFER
  -> opposite face
```

Thus `ORD-U` and `ORD-R` are retained as derived receiver interfaces, not
independent primitive roots, and

```text
RH + ORD-G -> MONTGOMERY_MAXIMAL_PNT.
```

### Universal graded target

`UNIVERSAL_GRADED_MONTGOMERY` asks, for every registered grade `c`, for
extremal constant

```text
|M0(c)|/(2*pi).
```

AM128 treats `AHVRPNT` and `RH` as fixed hypotheses and isolates three open
graded roots:

```text
AM128-G  AX_AHVR_GRADE_LATTICE_IDENTIFICATION
AM128-U  AX_UNIFORM_EXPLICIT_FORMULA_TAIL
AM128-R  AX_BLOCK_EXTREMAL_RECURRENCE
```

For complex `M0(c)`, recurrence is phase-covariant: both grade-dependent
extremal phase faces must be supplied unless a donor proves uniform recurrence
over the required phase set.

## Theoremic bridges

The active bridge layer consists of:

- `MONTGOMERY_ZERO_MASS_CONSTANT`, giving `1/(2*pi)`;
- `BESSEL_LOCALIZER_EXPANSION`, after the actual grade lattice is identified;
- `ORDINARY_CUBIC_SIGN_TRANSFER`, turning one ordinary face into the opposite
  face at triple time;
- `ZERO_AMPLITUDE_BRANCH`, giving vanishing normalized extrema when `M0(c)=0`;
- the ordinary and graded conditional capstone implications.

The scalar Bessel identity is not an analytical provider. The open part is the
identification of the actual AHVR graded observable with the common zero block
and multiplier `M0(c)`.

## Donor routes

### Upper donors

```text
AX_GRADED_HIGH_ZERO_TAIL
  -> AX_UNIFORM_EXPLICIT_FORMULA_TAIL
```

and, for the ordinary real statistic,

```text
MASTER_AFFINE_DIAGONAL_MODULUS
  -> AX_MONTGOMERY_AFFINE_KTAIL
  -> AX_MONTGOMERY_UNIFORM_BOUNDARY.
```

The qualitative fixed-system Hardy--Littlewood sector is not the quantitative
moving diagonal modulus required by Montgomery.

### Lower donors

```text
ELI
  -> AX_BLOCK_EXTREMAL_RECURRENCE
```

or

```text
phase-twisted FACE_RR
  -> AX_BLOCK_EXTREMAL_RECURRENCE.
```

Fejer inverse-gap sums, centered heat kernels, Skellam coefficient clouds,
return probabilities, and reduced resolvents are donor mechanisms. They are
not additional semantic roots.

## Master specialization

The ordinary Master route is

```text
MASTER_ZERO_LINE
+ MASTER_AFFINE_DIAGONAL_MODULUS
+ AX_ORDINARY_ONE_FACE_RECURRENCE
------------------------------------------------
MONTGOMERY_MAXIMAL_PNT.
```

Goldbach, Twin Prime, and the Master one-point sector are not required in this
specialization.

## Historical derivation sources

| Range | Source role |
|---|---|
| Li_79--Li_83 | target, zero mass, weighted phase receiver, upper frontier, King/AHVR receiver |
| Li_84--Li_94 | spectral upper donors and local prime moments |
| Li_95--Li_99 | centered Hardy--Littlewood expansion and moving aggregate |
| Li_100--Li_108 | local fourth/fractional moments, connected cumulant, reproduction and transports |
| Li_109--Li_115 | qualitative-LI and strong-ELI diagnostics |
| Li_116--Li_120 | arithmetic-rigidity and near-monotonicity diagnostics |

Canonical historical files:

```text
Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/
  MONTGOMERY_MAXIMAL_PNT.md
  MONTGOMERY_MULTISCALE_MOMENTS.md
  MONTGOMERY_LOCAL_PRIME_MOMENTS.md
  MONTGOMERY_CENTERED_HL_AGGREGATE.md
  MONTGOMERY_LOCAL_FOURTH_MOMENT.md
  MONTGOMERY_LOCAL_FRACTIONAL_MOMENTS.md
  MONTGOMERY_STRONG_ELI_OBSTRUCTION.md
  MONTGOMERY_ARITHMETIC_RIGIDITY.md
```

The obstruction and rigidity files are diagnostic. They reject invalid
shortcuts but are not forward prerequisites of the capstone.

## Consequence routes

- Pearson/odd-zeta packages may replace a primitive `MONTGOMERY_PNT`
  assumption by `RH + ORD-U + ORD-R`; this does not discharge their independent
  Hankel, denominator, Smith-layer, or rank obligations.
- Montgomery implies RH and therefore the ordinary zero-abscissa Mertens-energy
  exponent is zero. This is a consequence, not a Montgomery donor.

## Evidence boundary

Current status is static B-Tier analytical preparation.

No statement in this directory establishes:

- the ordinary or graded Montgomery conjecture;
- a current native Lean work pass;
- final certification;
- database admission;
- theorem-binary publication;
- automatic promotion of historical Li_79--Li_120 receipts to current source.

Package-local source and [`ENDPOINTS.json`](ENDPOINTS.json) own the current
Montgomery endpoint classification. Global tier registers provide broader
classification but do not replace this dependency detail.


### WA07 proof frontier

The one-root ordinary architecture has now been sharpened internally:

```text
WA07-F  positive-face sector
        fixed-slack ELI MGF donor identified
        tilt ~ H/log H
        time <= exp(H^(1+1/(r+1)))

WA07-H  high-shell sector
        OPEN:
        growing-order signed off-diagonal tuple cancellation
        k_h ~ log(Y h)
```

The upper packets use the Li_84 short smoothing scale
`r_Y=exp(-Y)Y^-2`, terminal height `T_Y=exp(Y)Y^4`, and an explicit
Fejér multiplier `sinc(r_Y gamma/2)^2`.

Matched tuple multisets give the Gaussian/Wick contribution theoremically.
The remaining research target is the signed nonmatching tuple cloud:

```text
WA07-H_CRITICAL_HIGH_SHELL_OFF_DIAGONAL_SIGNED_LOSS
```

This is an internal proof decomposition; it does not add another semantic
root to the ordinary capstone.
