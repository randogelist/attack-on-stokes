# R05 · RR scale profile

This is a set of Lean source candidates. The first BX26 work request
`rr-bx26-e09-394def2f55-a` stopped during private source checkout on
Leaner 09. Lean did not start. No result from that run applies to these
files. The earlier FullDirichlet job covers its own revision only.

## Start with BX26

The package `rh-red/prime-root` contains
`RHRedPrimeRoot.RRProfile.BX26.main`. Its converse uses weak PNT, the
level-one prime-square lower bound and the project's FullDirichlet
implication. Its forward theorem takes an integrated error envelope as
a hypothesis. The package here, `rh-red/rr-profile`, imports the contour
assembly from `CXFourthConverse` to supply that envelope. The contour
assembly and all its dependencies still require a matching native build.

Write L(n) for the running LCM from 1 through n with L(0) = 1.
Set V(0) = 1 and V(n+1) = V(n)L(n). The main statement in
`RRProfile.BX26.main` compares the following integer test with the
project's full Dirichlet strip statement.

    V(2j²) < 4^(j³) V(j²)^4    for all j ≥ 2

The classification theorem treats the base 4 as optimal for the test
starting at 2. At j = 2 the exact ratio is 10500. In the centered
inequality the comparison of exponents uses 10j² − 16 + 2j³ ≤ 5j³.
Cancelling 2^(j³) leaves the exponent 4j³ before taking square roots.

The integer J(j) is the binary logarithm, rounded down, of the integer
quotient V(2j²) / V(j²)^4, with J(j) = 0 for quotient zero.
`J_iff_full` uses J(j) < 2j³ at every j ≥ 2. The weaker test in
`odd_J_iff_full` allows any fixed positive integer multiplier of j³
and only asks for the bound at sufficiently large odd j. The proof
passes to the next odd square, uses the Chebyshev bound in the gap,
and applies the resulting cubic estimate twice. A persistent positive
quartic deficit would contradict weak PNT along the doubled indices.
Neither direction establishes that the test holds unconditionally.

## What the sources cover

All entries in this table are drafts. Modules beginning with BX or Joint
are under `RHRedPrimeRoot.RRProfile` in the sibling prime-root package.

| Target | Source content | Remaining work from the paper |
| --- | --- | --- |
| BX22 | Normalized zeta tails, triangular determinant, inverse extraction, exact worst-case finite error | Identify the measure and Herglotz Taylor coefficients analytically and prove the sharp asymptotic in (38) |
| BX23 | Fixed-height spectral criterion, including coincident Cayley values with positive real weights | Instantiate the actual zero families and prove the quantitative prefix limit and single schedule in (39)–(41) |
| BX24 | Scaled error budget, integer excess, score bounds and a conditional schedule criterion | Derive the AHVRPNT cutoff errors from the analytic functions, supply certified finite approximations and establish (44)–(45) |
| BX25 | Shifted Gaussian inversion and eventual rounding under explicit errors, plus an inverse-moment test at a known height | Construct and bound the residue-class sums, detect the grid components and prove the original mixed-column estimates in (46)–(48) |
| BX26 | Base-four reduction, integer J thresholds, eventual odd-square converse, separate contour connection | Check the contour imports, prove the complete two-sided centered bound, subcubic sharpness and displacement limits (50), (54)–(55) |

## Joint fixed-height result

`Joint.main` imports the four spectral modules. The input spectrum has
positive integer multiplicities, strip displacements with absolute real
part below one, finite total absolute weight and only finitely many
ordinates in a bounded interval. It need not be invariant under
negation. Both reciprocal powers enter the same sum, and repeated
bases retain a positive real coefficient.

`Joint.Spectrum.guard_iff` takes two sequences of certified integers.
It equates the line condition with both the all-index and eventual
vanishing of their excess. `Joint.Spectrum.main` specializes the test
to ideal real rounding with downward ties. This specialization does
not implement a finite evaluation algorithm for an infinite sum.

`Joint.Spectrum.center_limit` uses a different inverse column on the same
data. Under the line condition, the final unmixed moment converges to
the sum of multiplicities at the selected height. At any other fixed
zero the corresponding power decays, and the absolute weights dominate
the series. This does not locate unknown ordinates or give a stopping time.
