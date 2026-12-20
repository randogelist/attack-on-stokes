# QQRH prime-root arithmetic · Part B

This is a work package for the original `CX_this.lean`. The specific score from
§04 of the B-Tier register is `QQRHPrimeRootArithmetic.PartB.score`. It includes
the rational first-success search and the extension by zero below 1024.

## Current proof boundary

The Lean source is under development. The main reduction has one argument.

```lean
theorem partB_of_budget (B : GaussianBudget) : CX_this score :=
  partB_of_raw (eventualRaw_of_budget B)
```

The outstanding `GaussianBudget` is a real-variable integral estimate without
primes, characters or zeta zeros in its statement. Its paper derivation is
in `GaussianBudget.md`. The current package does not contain a Lean proof
of that estimate. The reduction and all new dependencies require native checks.

The intermediate `EventualRaw` requires |E − 1/2 − Σ g(p)| ≤ 15/4 for both shifts,
every admissible width and all sufficiently large m. This is a sufficient
estimate. No global proof of this estimate is postulated. The threshold
comparison uses 15/4 + 1/32 < 4 and a discrete Bernoulli inequality to
prove vanishing of the integer score on the entire tail.

The work target also checks a separate reduction from the finite Gaussian
envelope. It uses the project bound on zero mass and the low-height theorem.
The project input `RHRed.Box.cap` is proved from the compact arithmetic
prime-error estimate and a one-sided criterion. Applying the same bound at
all scales already yields RH. No RH or GRH conjecture is an input.
The equivalence field in the frozen endpoint uses separate derivations of
the two sides. The independent score-detection argument is in §09 of the
paper register.

## Sources

| File under QQRH_PartB | Purpose |
|---|---|
| Spine/Score.lean | Full integer score |
| Spine/Jump.lean | Finite residue certificate and both jumps |
| Spine/TermProof.lean | Assembly of rational interval soundness and convergence |
| Spine/Threshold.lean | Strict threshold and eventual vanishing |
| Spine/RawEndpoint.lean | Cofinal factor witness and endpoint assembly |
| Spine/GaussianAbel.lean | Finite Abel identity and prime-error envelope |
| Spine/PrimePowers.lean | Bound on the contribution of prime powers |
| Spine/GaussianDerivative.lean | Derivatives in logarithmic coordinates |
| Spine/ZeroHeight.lean | Alternative with the existing zero-mass bound |
| Spine/GaussianWave.lean | Uniform primitive estimate for the finite zero sum |
| Spine/Variation.lean | Gaussian derivative variation and uniform wave bound |
| Spine/AbelReduction.lean | Reduction to the single real-variable estimate |
| main.lean | Main reduction |
| Work.lean | Combined work checks |

The JavaScript check covers the finite rank table and scalar error budgets.
It does not check Lean proofs. Only a native result bound to the exact source
and work target can establish the status of those proofs. A successful check
of a reduction with an input would still leave that input to prove.
