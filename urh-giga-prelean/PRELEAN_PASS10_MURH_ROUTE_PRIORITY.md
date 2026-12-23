# PreLean pass 10 — prioritize the direct M_URH fit attachment

## Route comparison

Two source-level receivers are available:

1. M_URH route:
   GIGA fixed-scalar certificate -> fit-deficiency estimate -> frozen
   integrated potential -> AllPass -> SpecNonhalt -> selectedUniversal.

2. Grand finite-Laguerre route:
   GIGA -> universal automorphic Taylor/Laguerre coefficient control
   -> GRAND_RH_on U -> GrandDirect -> selectedUniversal.

Both are open. The M_URH route is now the preferred active derivation
because the GIGA source already has a purpose-built `fit_deficiency_bound`
whose inputs are the same algebraic scalar, p-adic rows, prime table and
denominator saturation supplied by CX_GIGA_GP. Its receiver also directly
targets the frozen selectedUniversal construction.

The finite-Laguerre route needs a coefficient-level realization for every
automorphic datum in an all-number-field/all-degree universe and a
subexponential cancellation estimate. That is a wider bridge and should
remain an alternate route unless the direct fit coupling fails.

## What is actually reusable

- `GPArithmetic.cx_giga_gp_nativeCertificate`: exact prescribed-scalar
  native certificate for every GIGA Data instance.
- `NativeCertificateData.nativeGIGA_local_bound`: exact local bound
  preserving the same scalar.
- `GPArithmetic.fit_deficiency_bound`: existing residual deficiency
  estimate from a genuine fit family and matched local rows.
- `ActualGIGAFitAdapter_residual_bound`: exact adapter to that theorem.
- `ActualGIGAFitAdapter_residual_eq_one`: exact zero residual for the
  adapter's own saturated table.
- `MURHDirectReceiver.specNonhalt_of_integratedCubicBound`: actual frozen
  receiver from integrated cubic control to SpecNonhalt.
- `MURHEquivalence.all_pass_iff_rows` and
  `spec_nonhalt_iff_target`: existing row and selected-target receivers.

## The remaining mathematical obstruction

The fit adapter's scalar is explicitly constrained to equal
`Wstar Q D`; it cannot replace it by the M_URH dyadic scalar.
The source notes identify `W_GP=A0*Zplus` and
`W_scalar=2^(-Z)`. The exact identity or controlled quotient, including
the local/ramified factors, is still missing.

Even after scalar coupling, the actual fit family, auxiliary polynomial,
inverseProduct and local row estimates must be constructed so that the
residual estimate implies the integrated potential bound uniformly in
j,k. This is WX01, not a consequence of residual=1 alone.

## Active target register

Use `DAI/GIGA_GP_URH_B-TIER.txt` as the active B-Tier file.
WX01: fit/scalar coupling and integrated-potential control.
WX02: actual selected-family RowCalibration.
WX03: exact two-way Coverage for selectedUniversal.

Remaining WX endpoints: 3.