# CriticalResidue r13 on Lean 4.33.0

This work check uses `Local_bin/CollatzDeltaOne` and its existing
`NativeMathlib433` dependency. The Lake target is
`+CollatzMonks.CriticalResidue.main:leanArts`.
The [original r13 source](https://github.com/randogelist/attack-on-stokes/tree/984ae44a5a68db4bff8cd71684e87ec9e367bf13/Local_bin/CollatzMonksCriticalResidue)
remains separate. Its Lean 4.35.0-rc2 binaries are not inputs here.

## Scope of the declarations

* `native_result` uses the project's `ChainBound.density` and its
  exact lower bound. It includes strict positivity, the limit along
  3j+2, attainment and the exact value of each finite minimum, and
  convergence of the ordinary product to δ²(1−δ). The centered product
  still requires the two limits in `CenteredPrefix`.
* `vanishing_iff_collatz` uses `Component.ordinary_iff` to identify
  vanishing of the ordinary product with the ordinary Collatz conjecture.
  The proof does not establish vanishing.
* `positive_on_progressions` transfers positive lower density to each
  progression of positive step. It does not assert equality of the limits.
* `of_interval` takes the finite `IntervalBound (2^38053)` on odd
  eventual hits. It delivers the entire r13 `Conclusion`, including
  the sharp floor 3 / 2^38053. This estimate is separate from the
  unconditional bound in `native_result`.
* `main` and `delta_one_bound` additionally require the common density
  on all progressions. The conclusion type of r13 is preserved, with both
  inputs explicit in the theorem signatures.
* `of_fast_count` obtains the same conclusion from the common progression
  limit and the deadline count defined by the project's
  [interval transfer](../../CollatzDeltaOne/PrimeTransfer/Prices/IntervalTransfer.lean).
  Its finite estimate is the first part of Rahil Banthia's
  [fast_count](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/IntervalSolution.lean).

A successful check of this package would verify only these declarations
with their stated premises. It would leave the two external inputs of
the original r13 to be proved on this toolchain.
