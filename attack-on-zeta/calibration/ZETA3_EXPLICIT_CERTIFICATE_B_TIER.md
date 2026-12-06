# Zeta(3): explicit coefficient certificates for actual roots

Status: B-Tier finite construction; both assigned native workers 3 and 4
passed this target at `5f34ca3d318059788530b8c19e20443bf3393076`.
Run `47656584333`, attempt 1; E3 job `146104391358`, E4 job `146104391348`.
The matching receipt is `ZETA3_ORDER_FIVE_DUAL_NATIVE_PASS.json`.
All five reported declarations depend only on `propext`, `Classical.choice`,
and `Quot.sound`. Arithmetic cofinality remains open.

## Reusable certificate

`Zeta3ExplicitRootCertificate.IntegerRootCertificate` records an integer
vector p of length n+1, an integer S, and a rational r satisfying:

1. S is nonzero and is the sum of p's coefficients.
2. Every reciprocal-cube row vanishes:
   sum_i p_i/(i+j+1)^3=0 for 0<=j<n.
3. The harmonic readout is sum_i p_i H_i^(3)=S*r.

Dividing p by S gives the existing normalized annihilator. The already
proved all-order nonzero-slope theorem identifies its candidate with
`determinantRoot 3 n`. This avoids expansion of an explicit (n+1)-square
determinant. The certificate requires only finite rational equalities and
has no enclosure, cofinality, or irrationality premise.

## Order-five instance

The six integer coefficients are:

```text
-403151306884913922111001
27854514904167852443829000
-323282931754120093334187000
1263635936276731942746752000
-1943101040552306957892339000
1014179547047986254333763008
```

Their sum is 38882874615574084375707007. The exact root is

\[
r_5=\frac{1261192519455766544608793689103}
{1049837614620500278144089189000}.
\]

The new source proves each row and the harmonic readout by ordinary finite
arithmetic. It exposes the reduced numerator and denominator through an
explicit rational normal form, then proves the actual-root shifted check
at k=6, n=5. The constants are F=720, S=1764, T=900.

The constructed analytic enclosure then yields

\[
865<720\zeta(3)<866.
\]

Consequently zeta(3) differs from every rational whose denominator divides
720. In particular denominators 9 and 16 are excluded; they did not divide
the earlier multiplier 120. This is a finite extension, not irrationality.

## Native work target

```text
package: attack-on-zeta
target: +OddZetaConditional.Zeta3OrderFiveWorkCheck:leanArts
workers: leaner-e-03, leaner-e-04
```

The target prints the exact types and axiom dependencies of the reusable
root certificate, order-five identity, actual shifted check, explicit
720 cell, and divisor-720 exclusion. All new declarations have proof
bodies; no native_decide, research axiom, or known irrationality result
is used. No local Lean/Lake/kernel process is run.

Matching native results are recorded in the accompanying receipt. A native work pass
does not establish the open CofinalShiftedCertificate, final certification,
database admission, or a published binary.
