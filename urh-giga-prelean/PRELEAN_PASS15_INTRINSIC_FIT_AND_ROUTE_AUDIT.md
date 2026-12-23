# PreLean pass 15 — same-witness intrinsic fit closure and route audit

Base: 207fc45e79d9bbdecb3c5df37b407ac470048aaa
Target: CX_GIGA_GP -> M_URH -> selectedUniversal
Mode: B-Tier / pre-lean

## 1. GPFit -> IntrinsicFit -> IsFitFamily

The exact same-twist conversion is now prepared in
`URHGIGAPreLean/GPFitToIntrinsicFit.lean`.

Given `o : D.GPFit θ`, the intrinsic characterization requires:
- coprimality;
- for each lift j, an `IntrinsicBudget D θ j`;
- for each ramified pair/sign, a `HeightLe (D.x^999)` bound.

The first field is exactly `o.coprime`.

For the denominator budget, take the exact local price

  γ(p) = gpBeta D p = gpRowBudget D p * log p.

`o.proj j i` supplies both `TestsAt` inequalities at precisely this
price. `gp_spare` gives

  gpBeta D p + gpExtra D * gpUnit D p <= gpLoose D p,

and `gpExtra` and `gpUnit` are nonnegative. Hence
`gpBeta D p <= gpLoose D p`. The existing public `gpLoose_sum` then gives

  sum_{p in T} γ(p) <= B₀.

`budget_of_tests` constructs the required `IntrinsicBudget`.

For the height field, `o.inv` supplies the pointwise estimate

  ||i(ratio(theta^j,s)^(-1))||
    <= exp(9 * crudeUnit(D,p) * log p).

The source `AHVRSeven.A01.prime_budgets` proves the finite sum of these
exponents is at most `D.x^999`. Its proof is copied into the prepared
public helper `gpFit_prime_budgets_public`. `HeightLe.of_le` therefore
constructs the exact height field.

Finally, `fit_iff_intrinsic` yields `D.IsFitFamily θ` without changing
the witness. `exists_gpFit_and_isFitFamily` then obtains both structures
from one call to `D.exists_gpFit`.

This closes the common-witness/fit-family subbridge on paper. It does
not yet produce the inverseProduct lower comparison, auxiliary P, or
the M_URH integrated-potential estimate.

## 2. Projection-cost caution retained

`projectionCost` still uses `Classical.choose` on the denominator
existential in `IsFitFamily`. The conversion above constructs the
existential using `gpBeta`, but does not prove that the selected
`choose` witness is that explicit function.

Therefore no equality `projectionCost = gpProjection` is asserted.
The safe alternative remains `GPArithmetic.deficiency_bound` with
explicit `proj = gpProjection`, whose finite sum is bounded directly.

## 3. Important limitation of the residual route

The fixed-scalar CX certificate already proves `GIGA_GP b κ`, hence
`residual(b,κ)=1` and `log residual=0` exactly.

Consequently, applying `fit_deficiency_bound` to that exact same table
can yield only a zero left-hand residual-defect bound against a
nonnegative allowance. It does not by itself imply the signed M_URH
integrated-potential estimate. Do not treat residual saturation as the
missing M_URH statistic bound.

The selected-window zero-defect route is a separate possibility:
same-scalar residual one removes the defect term from an already-proved
selected-window estimate. But the fixed-modulus twist prime, successful
window cofinality, and universal zero-transport/coverage are still open.

## 4. O02 alternative updated at the latest repository head

The latest O02 field-row work now has a valid common-compositum tower
construction K_j = L_1...L_j E_1...E_j, where L_i enumerate finite
Galois fields and E_i are GIGA quadratic/cyclotomic fields.
This fixes the earlier cofinality problem: every finite number field
embeds in some K_j.

However, a prime splitting in E_j need not split in K_j. Its Frobenius
may have residue degree f>1 in K_j, so its first full Dedekind Euler-row
contribution occurs at p^f. The new `FieldFourth` receiver correctly
retains these prime-power terms, but a Riesz lower bound with the required
linear main term is still missing.

Thus the O02 field-row alternative is more precise, not closed. It does
not replace the direct M_URH target yet.

## 5. Active WX register

WX01 — actual fixed-scalar/provider bridge:
- authenticate the analytic `Wstar=A0*Zplus` instance and its algebraicity;
- construct useful nonempty ramified-use data and auxiliary P;
- prove the inverseProduct local comparison at deficient primes;
- derive the uniform signed M_URH integrated-potential bound, or close
  the selected-window route with its exact quantifiers and zero transport.

WX02 — RowCalibration for the actual selectedUniversal obstruction rows.

WX03 — exact two-way Coverage for the selected receiver.

Fit-family existence is now a BX-level on-paper subbridge; projectionCost
witness equality is not claimed. No WX parent is closed.

## Evidence

- `GPFitToIntrinsicFit.lean` prepared and indexed from Main.
- The public height-budget helper copies the existing A01 prime-budget
  derivation; no new analytic estimate is asserted.
- No Lean compilation or kernel verification.
- No worker assignment or CI submission.
- No CX-only URH theorem established.

Remaining WX endpoints: 3.