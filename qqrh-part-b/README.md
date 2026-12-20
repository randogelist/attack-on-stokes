# QQRH prime-root arithmetic · Part B

This is a work package for the original `CX_this.lean`. The specific score from
§04 of the B-Tier register is `QQRHPrimeRootArithmetic.PartB.score`. It includes
the rational first-success search and the extension by zero below 1024.

## Ready for a first native pass

The scoped target is `+QQRH_PartB.main:leanArts` with Lean 4.33.0.
This is a source review assessment. No native result exists for this
revision. Earlier checkout failures occurred before Lean ran.

The draft ends in `QQRHPrimeRootArithmetic.PartB` with

```lean
theorem partB : CX_this score :=
  partB_of_budget gaussianBudget_proof
```

The candidate supplies the real-variable estimate internally. The original
reductions `partB_of_budget` and `partB_of_raw` remain available separately.
`GaussianBudget.md` gives the paper argument and the explicit bounds used
in the draft. Both `main.lean` and the root module include an example at
the fully qualified type, so the scoped target includes that check.

The draft exposes two additional declarations for separate review.

```lean
theorem partB_score_tail : ∃ m₀ : ℕ, ∀ m ≥ m₀, score m = 0 :=
  score_eventually_zero termRounding (eventualRaw_of_budget gaussianBudget_proof)

theorem partB_factor16 : PrimeRootFactor16 score :=
  factor16_of_eventual termRounding (eventualRaw_of_budget gaussianBudget_proof)
```

The intermediate `EventualRaw` requires |E − 1/2 − Σ g(p)| ≤ 15/4 for both shifts,
every admissible width and all sufficiently large m. This is a sufficient
estimate. No global proof of this estimate is postulated. The threshold
comparison uses 15/4 + 1/32 < 4 and a discrete Bernoulli inequality to
prove vanishing of the integer score on the entire tail.

## Project dependencies

The equivalence in the frozen endpoint combines two separate arguments.
`factor16_of_eventual` obtains the cofinal score inequality from eventual
vanishing. `reflectCap` uses the project's `RHRed.Box.cap` at a scale chosen
for a hypothetical zero right of the critical line. This all-scale bound
already suffices for RH. Its upstream compact prime-error estimate and the
one-sided zero criterion are critical dependencies. The endpoint takes no
explicit RH argument. This construction does not independently establish RH
from the score inequality. The separate paper argument is in §09 of the register.

The finite wave bound also applies `RHRed.Box.cap`. The two sides of the
equivalence share that upstream result. The score calculation itself does
not invoke `reflectCap`. The Gaussian budget, jump, interval rounding and
factor transfer modules each have a separate import path that avoids RHRed.

This package belongs in the `qqrh-part-b` directory of the existing project.
It is a source overlay
for the project layout at `a081d89aac2ad8e928e0555197237f3ac49abce3`.
The sibling directories `attack-on-primes`, `rh-red` and `LeanCutout` are
required by the Lake configuration and are outside the archive.

## Sources

| File under QQRH_PartB | Purpose |
|---|---|
| Spine/Score.lean | Full integer score |
| Spine/Jump.lean | Finite residue certificate and both jumps |
| Spine/TermProof.lean | Assembly of rational interval soundness and convergence |
| Spine/Threshold.lean | Strict threshold and eventual vanishing |
| Spine/Factor.lean | Cofinal factor witness from eventual vanishing |
| Spine/Cap.lean | Reflection using the all-scale cap |
| Spine/RawEndpoint.lean | Assembly of the frozen endpoint |
| Spine/GaussianKernel.lean | Score weight and wider Gaussian integral |
| Spine/GaussianAbel.lean | Finite Abel identity and prime-error envelope |
| Spine/PrimePowers.lean | Bound on the contribution of prime powers |
| Spine/GaussianDerivative.lean | Derivatives in logarithmic coordinates |
| Spine/LowHeight.lean | Project low-height zero exclusion |
| Spine/GaussianWave.lean | Uniform primitive estimate for the finite zero sum |
| Spine/Variation.lean | Gaussian derivative variation and uniform wave bound |
| Spine/AbelReduction.lean | Reduction to the single real-variable estimate |
| Spine/BudgetDefinition.lean | Exact real integral statement |
| Spine/BudgetBasis.lean | Parameter ranges, derivative estimate and Gaussian tails |
| Spine/BudgetMain.lean | Tilted Gaussian integral and integration by parts |
| Spine/BudgetLow.lean | Lower integral and upper boundary |
| Spine/BudgetHigh.lean | Upper integral against the prime-error bound |
| Spine/Budget.lean | Uniform cutoff and the candidate GaussianBudget proof |
| main.lean | Reductions, endpoint and requested axiom reports |
| Work.lean | Auxiliary checks including the earlier XiMass and PrimeGaussian approaches |

## What remains to check

The main target excludes the older Gaussian, Assembly, EventualMass and
ZeroHeight modules. Its 34 local source files contain the active route.
The native build must still elaborate the proof terms and reduce the finite
residue certificate. The time and memory cost of that reduction is unknown.

The main file requests axiom reports at twelve points, including the two
jumps, the project cap, the factor result and the final endpoint. The imported
prime-seed source declares `RECORD_SEED_IS_PRIME` for a different seed. The
draft uses seed 5. Check the reports for that declaration, proof placeholders
and any other inputs beyond the standard Lean foundations.

`CheckPrelean.cjs` inspects local imports, selected declarations, common
placeholder tokens and numerical test cases. `CheckResidues.cjs` checks
the residue ranks and transitions. These scripts do not elaborate Lean or
inspect the axioms of imported theorems. Verification requires a native
result for this source and review of the dependency reports from `main.lean`.
