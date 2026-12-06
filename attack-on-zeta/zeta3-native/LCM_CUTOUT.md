# LCM arithmetic cutout for native ζ(3) assembly

## Status and scope

`LCMArithmetic.lean` is a source candidate for
`OddZetaConditional.Zeta3Native.LCMArithmetic`, namespace `Zeta3Native`.
It targets Lean 4.33.0 and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.
Native compilation has not been run for this candidate. No local Lean, Lake,
kernel audit, hashing, or remote execution was used to prepare it.

The file contains proofs with explicit hypotheses, no `axiom` declarations
and no `sorry` placeholders. It proves the denominator bridge; it does not
claim an unconditional ζ(3) endpoint or supply an AHVRPNT theorem.

## Existing finite arithmetic retained from pinned Mathlib

The canonical denominator is already defined by Mathlib as

```lean
def Nat.lcmUpto (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id
```

The exact finite identification is also already available:

```lean
Chebyshev.psi_eq_log_lcmUpto (n : ℕ) :
  Chebyshev.psi (n : ℝ) = Real.log (Nat.lcmUpto n : ℝ)
```

`log_lcmUpto_eq_psi` exports its reverse orientation. This is a retained
Mathlib endpoint, not a new unproved arithmetic axiom. The relevant pinned
source is [Mathlib/NumberTheory/Chebyshev.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/Chebyshev.lean).

Its supporting finite identities are `Nat.factorization_lcmUpto`,
`Nat.lcmUpto_eq_prod_pow_log`, `Nat.lcmUpto_eq_prod_pow_floor` and
`Chebyshev.psi_eq_sum_mul_log_prime`. They identify the same prime-power
exponents on both sides. The source also supplies `Nat.lcmUpto_pos`, used
to justify taking logarithms of positive powers.

No duplicate LCM definition is introduced by this cutout. The separate
Beukers cutout can identify its interval LCM with `Nat.lcmUpto` by reflexivity.

## Proved bridge and exact assumptions

Let `D n = Nat.lcmUpto n`. The general pointwise theorem is:

\[
a>0,\qquad k c\le\log a,\qquad \psi(n)\le cn
\quad\Longrightarrow\quad D(n)^k\le a^n.
\]

The proof is finite order arithmetic once the actual-psi estimate is supplied:

\[
\log(D(n)^k)=k\psi(n)\le kcn\le n\log a=\log(a^n).
\]

Both powers are positive, so logarithm monotonicity gives the conclusion.
The only sign facts used in multiplying the two inequalities are
`0 ≤ (k : ℝ)` and `0 ≤ (n : ℝ)`; no positivity assumption on `c` is hidden.

The exported theorems are:

| Declaration | Role |
|---|---|
| `log_lcmUpto_eq_psi` | Exact finite LCM/psi identification. |
| `lcmUpto_pow_le_pow_of_psi_budget` | General pointwise exponent `k` and base `a`. |
| `lcmUpto_cube_le_pow_of_psi_budget` | Cubic case under `3*c ≤ log a`. |
| `eventually_lcmUpto_cube_le_pow_of_psi_budget` | Eventual cubic bound from an eventual actual-psi bound. |
| `lcmUpto_cube_le_twentyone_pow_of_psi_le` | Pointwise base-21 specialization. |
| `eventually_lcmUpto_cube_le_twentyone_pow_of_psi_le` | The exact eventual denominator estimate needed downstream. |

## Native endpoint to supply

The direct input to the base-21 bridge is

```lean
∀ᶠ n : ℕ in Filter.atTop,
  Chebyshev.psi (n : ℝ) ≤
    (Real.log (21 : ℝ) / 3) * (n : ℝ)
```

The output is

```lean
∀ᶠ n : ℕ in Filter.atTop,
  (Nat.lcmUpto n : ℝ) ^ 3 ≤ (21 : ℝ) ^ n
```

A native StrongPNT/AHVRPNT adapter must deliver the stated estimate for
Mathlib's actual `Chebyshev.psi`. A theorem about an abstract counting or
weight function needs its own identification bridge. The finite arithmetic
cutout does not assume that identification silently.

The original proof routes through ordinary PNT, then an eventual prime-counting
bound, then `d_n ≤ n^(π(n))`, before obtaining `d_n³ ≤ 21^n`. This cutout
replaces that route with the direct finite identity `log d_n = ψ(n)`.
The subsequent comparison with the preserved bound `J_n ≤ 2*ζ(3)*24^(-n)`
uses `(21/24)^n → 0` exactly as before.

The budget passed to the generic theorem may be weaker than a full PNT:
an eventual bound `ψ(n) ≤ c*n` with `3*c < log 24` is mathematically enough
for some decay base below 24. The particular base 21 is retained to match
the existing downstream argument without changing its numerical estimate.

## Remaining boundaries

There is no missing finite LCM identity in this candidate. Remaining work
is the native actual-psi estimate, assembly with the independent Beukers
positivity/integrality/decay cutouts, and assigned worker08 compilation.
The current eventual statement preserves a global limit argument. A merely
cofinal estimate would require a subsequence version of the final receiver.
