# PreLean pass 16 — remove duplicated fit-family adapter input

Base: 0638cd43eef9522ffb4d7ff2419c176d23cdf3c2
Target: CX_GIGA_GP -> M_URH -> selectedUniversal
Mode: B-Tier / pre-lean

## Adapter simplification

`GPFitToIntrinsicFit.lean` now supplies
`gpFit_to_isFitFamily D o` for the same stored twist θ.

`ActualGIGAFitAdapter` previously stored both
`gpFit : D.GPFit θ` and `fit : D.IsFitFamily θ`.
The second field is redundant. It has been removed. The residual-bound
adapter now passes

  gpFit_to_isFitFamily D B.gpFit

directly to `GPArithmetic.fit_deficiency_bound`.

This removes a duplicated supplier and guarantees that the fit-family
argument is derived from the exact GPFit witness retained by the adapter.

## Evidence boundary

This is a source-level dependency reduction only. It does not repair the
projectionCost chosen-witness issue, establish the deficient-prime
inverseProduct comparison, or make the residual bound informative under
the exact CX saturation `residual=1`.

No compilation or worker assignment has occurred.

Remaining WX endpoints: 3.