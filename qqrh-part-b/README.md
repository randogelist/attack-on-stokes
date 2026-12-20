# QQRH prime-root arithmetic · Part B

**Paper derivation on the project basis. The Lean candidate is unverified.**

The frozen endpoint is unchanged in `CX_this.lean`. The specific score from §04 is
`QQRHPrimeRootArithmetic.PartB.score`. The source in `QQRH_PartB/main.lean` states

```lean
theorem partB (R : TermRounding) (M : XiMass) (G : PrimeGaussian) :
    CX_this score :=
  ⟨frozenBX R M G, factor16 R M G⟩
```

The formal inputs R, M and G have paper arguments in §§04, 07 and 12.4 of
the separate QQRH_PRIME_ROOT_ARITHMETIC_B-TIER.txt register. They remain explicit until those
arguments have Lean proofs. The candidate has no closed, argument-free theorem
of type `CX_this score`.

## What supplies the estimate

The proof uses `RHRed.Box.cap` from the project's `rh-red` package. This result
uses the compact prime-error bound at modulus 18480 and a one-sided analytic
criterion. Its full family of bounds is equivalent in strength to RH.
Section 13 records the evidence for the existing project dependency.
There is no RH premise. This route does not establish the compact arithmetic
theorem independently.

At each admissible sample the Gaussian zero sum has modulus at most 1/40.
The paper estimate for the full score is 59/160 after all errors. The Lean
candidate allows an extra 1/32 for finite truncation, giving 2/5. Both are
below 1. Thus the original two-sample maximum is the scale itself and the
score is zero. The factor-16 witness is `max L 1024`.

## Files

| Source | Role |
|---|---|
| `Spine/Score.lean` | Rational interval algorithm, first successful precision, integer score and zero test |
| `Spine/Rounding.lean` | Per-term interval requirement R and propagation to a full sample |
| `Spine/Gaussian.lean` | Finite mass bound M, explicit formula estimate G and comparison using the project cap |
| `Spine/Jump.lean` | Both jump statements and a packed finite rank certificate |
| `Spine/Assembly.lean` | Factor witness and construction of the frozen BX conjunct |
| `main.lean` | Candidate Part B theorem with R, M and G explicit |

Paths in the table are relative to `QQRH_PartB/`. The equivalence in the
candidate is assembled by proving its two sides separately on the project
basis. Section 09 contains the independent implication from factor 16 to RH.

## Integration and checks

This source package sits alongside `attack-on-primes` and
`rh-red` in the same project checkout. The proposed Lake configuration uses
their existing packages and Lean 4.33.0. No external dependencies or compiled
binaries are bundled. The package configuration is untested. The upstream
seed module also contains a separate record-primality assumption. The
candidate uses the elementary chain lemmas at seed 5 and never invokes the
record-seed declaration.

The included JavaScript check reproduced the 30 residue-set sizes, all 9,240
rank entries, 855 admissible directed transitions and the rational error
budgets. The frozen source was compared byte for byte. These checks cover
finite data only. At preparation time no Lean compilation, theorem certification or publication
was performed for this package.
