# PreLean pass 11 — direct CX zero-defect shortcut

## CORRECTION: the one-coefficient-prime selection is unnecessary under fixed-scalar CX

The exact formal endpoint is:

    CX_GIGA_GP Wstar := ∀ Q D,
      FixedScalarGIGAAdmission D (Wstar Q D).

`cx_giga_gp_nativeCertificate` upgrades the admission for the same
prescribed scalar to `NativeGIGACertificate`. That certificate contains
the same reduced denominator `b`, exponent table `κ`, and
`GIGA_GP b κ` relation.

`GIGA_GP_iff_residual_eq_one` therefore gives:

    residual(b,κ) = 1
    log(residual(b,κ)) = 0.

If `Wstar(Q,D)` is the exact analytic scalar `A0*Zplus`, the denominator
defect term in the GP-AHVRPNT selected-window remainder estimate vanishes
directly. No selected coefficient prime `p_*`, max-ratio argument, or
one-place denominator transfer is needed for this implication.

## Distinguish the two primes

- `d`: the quadratic-twist prime, constrained by
  `d ≡ 9239 (mod 18480)`, used to obtain the required twisted zero-free
  region. This remains part of the selected-window analytic construction.
- `p_*`: the coefficient prime selected from the reduced norm denominator
  to control its total mass by one local quotient estimate. This is only
  needed in the weaker route where one has local quotient bounds but not
  exact same-scalar `GIGA_GP` saturation.

Under the fixed-scalar CX premise, `p_*` is redundant. Do not conflate it
with `d`.

## New Lean endpoint

`URHGIGAPreLean/SelectedWindowZeroDefect.lean` exposes:

- `cx_giga_gp_logResidual_eq_zero`;
- `selectedRemainder_of_CX_zeroDefect`.

The second theorem removes the logarithmic residual term from a
selected-window remainder inequality when it is built from the same
denominator/table supplied by the fixed-scalar CX certificate.

It does not prove that the selected windows exist or that the twist prime
`d` exists with all required properties.

## Corrected shortest route

1. Authenticate and freeze `Wstar(Q,D) = A0(Q,D) * Zplus(Q,D)`.
2. Assume the fixed-scalar `CX_GIGA_GP Wstar`.
3. Extract the native certificate for the same analytic scalar.
4. Obtain `residual(b,κ)=1`, hence `Δ=0` exactly.
5. Reuse the selected-window estimate with its defect term removed.
6. Establish the fixed-modulus twist prime and arbitrarily late successful
   fourth-power windows with the exact quantifier order.
7. Apply the existing selected-window zero-exclusion theorem.
8. Prove the exact primitive-family / Dedekind / Grand / Universal coverage.

## Remaining open work

- Exact authenticated definition and normalization of `A0*Zplus` as
  the prescribed `Wstar` in the formal CX endpoint.
- Existence of the twist prime `d` with the required zero-free property.
- Arbitrarily late selected fourth-power windows and uniform CX
  admissibility at those exact data.
- Scope of the zero-exclusion output: the registered twisted family is
  not automatically all primitive Dirichlet characters or all fields.
- Forward Dedekind-to-Grand and Grand-to-Universal zero transports, or
  an exact direct universal zero-defect domination theorem.

## Status

- Same-scalar residual saturation: exact consequence of fixed-scalar CX.
- Logarithmic residual term removal: prepared in Lean source, not compiled.
- Coefficient-prime `p_*` selection: optional weaker alternative, not
  needed when same-scalar GIGA saturation is available.
- Twist prime `d` and successful-window cofinality: WX.
- Primitive/all-field/Universal coverage: WX.
- No new native build, kernel verification, or proof promotion.
- CX-only URH remains unproved.