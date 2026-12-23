# O02 PreLean pass 17 — reuse the exact primeError transform

## 1. CORRECTION: no new partial-summation lemma is needed for the local quadratic transform

The compact source already provides the exact identity

    RHRed.Radial.primeError_eq_sum

for every `0 < z ≤ A`:

    primeError(d,M,z)
      = Σ_{ν≤A} lambdaClass(d,M,ν) * (A/ν - A/z)^+ / A
        - log(z)/φ(M) - Re(logDerivMean(d,M,1)).

This is exactly the triangular reciprocal kernel occurring in GIGA `primeSum`.
The previous pass 16 kernel calculation is therefore a normalization check;
the source theorem is the reusable formal endpoint.

## 2. Existing orbit/remainder identity

`RHRed.RadialOrbit.remainder_eq` proves

    D.remainder = D.a * (
      #D.thick * (primeError(d,N₀,x) - primeError(d,N₀,x₁))
      + #D.tops * primeError(d,1,x₁)).

Its proof uses:

- `primeError_eq_sum` at `z=x` and `z=x₁`;
- `re_logDerivMean_one` for the modulus-one constant;
- the exact orbit identity `RadialOrbit.orbit`;
- the thick/thin nominalWeight split.

This removes the need to manually differentiate or invert the divided Riesz kernel.
The actual GIGA analytic remainder is already a finite linear combination
of two quadratic-character primeError values and one modulus-one term.

## 3. What the GIGA fixed-scalar CX contributes

The current `CX_GIGA_GP Wstar` source defines, for every admissible `(Q,D)`,
`FixedScalarGIGAAdmission D (Wstar Q D)`. The fixed admission contains:

- one row family `y` and index parameter `nt`;
- the `GPIndexLe` estimate;
- the archimedean comparison of the exact prescribed scalar `Wstar`
  against `gpPplus`;
- all p-adic local norm bounds by `exp(gpTableCost)`.

`cx_giga_gp_nativeCertificate` upgrades this to the full native certificate
for the SAME scalar. It does not replace `Wstar` by an existential scalar.

The correct next arithmetic question is whether the analytic scalar's
archimedean lower/upper information, together with the fixed-scalar
comparison, yields the required upper bound on the specific linear
combination of `primeError` values in `D.remainder_eq`.

Do not infer that bound from `GIGA_GP` divisibility alone. The direction
of every norm inequality must be checked: the fixed admission's row
comparison is `‖Wstar‖ ≤ ‖gpPplus‖ * exp(error)`, while
`gp_forced_arch` gives a lower bound for `‖gpPplus‖`. Those two inequalities
alone do not upper-bound `gpPplus` or `D.remainder`.

An independent reverse archimedean estimate or a product-formula argument
for the same scalar is needed if the desired conclusion is an upper bound
on the primeError combination.

## 4. Quadratic analytic endpoint obtainable if that bound is supplied

For each quadratic base field `K_d`, the existing `isPolar_primeError`
identifies the poles/residues of `primeError(d,M,exp(v))` with differences
of zero orders of the quadratic twists `entireL (quadTwist ξ d)` and
`entireL ξ`.

Thus a sufficiently strong uniform primeError bound can be fed into the
existing polar zero-exclusion machinery for the corresponding quadratic
Dirichlet family. This is a more direct route than first converting
`primeSum` into an abstract Riesz mean.

However, the current fixed-scalar CX source does not itself state the
needed reverse bound, and the polar family is quadratic/Dirichlet, not
the full Dedekind family of arbitrary finite Galois fields.

## 5. All-Galois O02 still requires a separate bridge

`FieldLevels T` quantifies over cofinally late stages of a tower whose
background covers every finite number field. The GIGA field
`E=P.K(ζ_N)` is abelian Galois over Q. Its quadratic-character
`primeError` cannot by itself control the full Frobenius permutation
character of a nonabelian stage.

Even if the quadratic primeError route proves GRH for every quadratic
Dirichlet twist, it does not prove `FieldFourth K a` for arbitrary
nonabelian Galois K. The O02 target therefore still needs a genuinely
all-Galois readout or an independently proved transfer from the quadratic
family to the full Dedekind Euler row.

## 6. Next proof experiment

Prioritize the exact scalar inequality, not another kernel identity:

    CX_GIGA_GP(Wstar) + authenticated analytic bounds for Wstar
      -> upper bound for D.remainder

using the existing `RadialOrbit.remainder_eq` and same `(Q,D)`.

Then trace `primeError` through `isPolar_primeError` to determine the exact
quadratic zero-free conclusion and its exponent range. Keep the final
nonabelian `FieldFourth` transfer as a separate WX obligation.

## Evidence

- `RHRed.Radial.primeError_eq_sum`: source-read.
- `RHRed.RadialOrbit.remainder_eq`: source-read.
- `New.Endgame.PrimeError.isPolar_primeError`: source-read.
- `CX_GIGA_GP.lean`: exact fixed-scalar quantifiers and inequality directions read.
- No new Lean build, worker result, or kernel verification.
- Quadratic zero-exclusion conditional on a missing primeError bound.
- All-Galois O02 remains open; no proof promotion.