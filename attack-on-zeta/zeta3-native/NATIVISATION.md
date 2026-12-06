# First zeta-three nativisation: arithmetic boundary and retained analytic kernel

Branch: `main`. Target: soft A-Tier.
Recorded source: `86ffad368e3ffca6ed3691da3e60e3766d86eb46`.
Recorded state: **published and submitted; no matching native result observed**.
Worker: `leaner-e-08`.
Request identifier: `zeta3-nativisation-20261206-e08-r1`.
Package: `attack-on-zeta`.
Target: `+OddZetaConditional.Zeta3Native.NativeWorkCheck:leanArts`.
Separate compatibility request: `zeta3-arithmetic-compat-20261206-e08-r1`, also
on worker08, for
`+OddZetaConditional.Zeta3Native.ArithmeticCompatibilityWorkCheck:leanArts`.
Toolchain: `leanprover/lean4:v4.33.0`.
Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.

This document records the first published nativisation stage. The subsequent
[finite-arithmetic and explicit-envelope stage](FINITE_NATIVE.md) supersedes
its selected LCM/psi and error-envelope implementation. The earlier requests
remain immutable at Test commit `ed2ca815a4b7dee09d51653b907a81be0415874d`.
At the next one-shot inspection, their matching
[workflow](https://github.com/randogelist/test/actions/runs/47688923010) was
scheduler-queued; this is not a native execution or result observation.

The last passed soft-A source is
[`9255d9ee1617c63af752e086184b21ecd7d38146`](https://github.com/randogelist/attack-on-stokes/tree/9255d9ee1617c63af752e086184b21ecd7d38146/attack-on-zeta).
Its immutable [r4 result](evidence/zeta3-soft-ahvrpnt-20261206-e08-r4.json)
is retained unchanged. That result does not verify the new source described here.

## 1. Concrete changes

| Edge in the previous selected proof | Current native replacement | Evidence at preparation |
| --- | --- | --- |
| Raw arithmetic definitions imported through the legacy module and sharp donor stack | `ArithmeticInput.lean` contains only the five literal definitions; their global names and definition bodies are preserved | Static source comparison; native check pending |
| `SoftA` imports the mixed StrongPNT/AHVR `Spine` | `SoftA -> NativeAHVR -> NativeReceiver`, with the direct AHVR literal and envelope adapters | Static project import closure; native check pending |
| Denominator bound required for every sufficiently large index, at fixed base 21 | A generic cofinal denominator contract for any real `0 <= a < 24` | New proof body; native check pending |
| Scalar-series convergence proved through a special value of zeta at two | Native real p-series summability, shifted by one | Same statements, new proof bodies; native check pending |
| Cubic divisibility passed through an integrally closed ring equivalence | Elementary `pow_dvd_pow_of_dvd` applied to the retained finite-LCM divisibility proof | Same statement, simpler proof step; native check pending |
| Full `Mathlib.Tactic` umbrellas and unrelated direct source imports | Specific tactic and mathematical imports in the selected project files | Static source inventory; native check pending |

No additional project axiom is introduced. The selected `SoftA.AHVRPNT` name
and exact type are unchanged. The preserved original package and historical
mixed-provider assembly remain separately available.

## 2. The weaker arithmetic interface

Let `d_n = Nat.lcmUpto n`. The new definition is:

```lean
Zeta3Native.NativeReceiver.CofinalDenominatorBound (a : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (Zeta3Native.denominator n : ℝ) ^ 3 ≤ a ^ n
```

Its concrete receiving theorem has the following public signature:

```lean
Zeta3Native.NativeReceiver.irrational_of_cofinal_denominator
    {a : ℝ}
    (ha0 : 0 ≤ a)
    (ha24 : a < 24)
    (hD : Zeta3Native.NativeReceiver.CofinalDenominatorBound a) :
    Irrational Zeta3Native.zetaThree
```

The Beukers inputs are supplied by `beukersEndpoints`, whose source proof
bodies are attached in `BeukersReplay.lean`. They are not additional premises
of this concrete receiver.

The mathematical reason cofinal indices suffice is explicit. The retained
proofs give, at every index,

\[
0<J_n\le 2\zeta(3)24^{-n},\qquad
d_n^3J_n=A_n\zeta(3)+B_n,\quad A_n,B_n\in\mathbb Z.
\]

At each good denominator index this yields

\[
0<d_n^3J_n\le 2\zeta(3)(a/24)^n.
\]

Because `0 <= a/24 < 1`, the upper bound is below any prescribed positive
tolerance beyond a cutoff. Cofinality supplies a good index beyond that cutoff.
The elementary integer-form receiver then rules out a rational zeta value:
clearing its fixed rational denominator would produce an integer strictly
between zero and one. No explicit subsequence or repaired finite prefix is needed.

The module also retains an eventual all-index interface and its conversion to
the cofinal interface. Base 21 is a specialization, rather than a fixed feature
of the generic receiver.

## 3. What AHVR supplies directly

The selected raw input remains:

```lean
AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
  (1 : DirichletCharacter ℂ 1)
```

Its literal finite statistic is identified with Chebyshev psi by
`AHVRLiteralBridge.lean`. The existing envelope proof gives

\[
|\psi(x)-x|\le C(L+\log x)^2\sqrt{x}
\quad\Longrightarrow\quad
\psi(x)\le(1+\varepsilon)x\quad\text{eventually}
\]

for every positive `epsilon`. The new adapter permits any positive base `a`
with `1 < log(a)/3`. Choose `epsilon = log(a)/3 - 1`. The exact retained identity

\[
\log d_n=\psi(n)
\]

then supplies `d_n^3 <= a^n` eventually, hence cofinally. For the selected endpoint,
the existing numerical proof gives `1 < log(21)/3`, and `21 < 24` supplies the
required contraction. No theorem about the prime-counting function is inserted.

The selected source path is:

1. `ArithmeticInput`: exact raw arithmetic definitions, with no axioms.
2. `AHVRLiteralBridge`: finite principal-character identification.
3. `AHVREnvelope`: the one-sided eventual psi budget.
4. `LCMArithmetic`: exact psi-to-LCM transfer.
5. `NativeReceiver`: cofinal denominator control plus actual Beukers source proofs.
6. `NativeAHVR`: composition, retaining one explicit raw-estimate hypothesis.
7. `SoftA`: selection of the existing single project axiom and the three actual-zeta endpoints.

The two dependency branches remain mathematically distinct. AHVR supplies the
prime-power/denominator estimate. The retained polynomial, integral and
integrality proofs establish the zeta-specific integer linear forms. Their
proof bodies are kept; none is silently folded into the AHVR axiom.

## 4. Literal definitions and compatibility

`ArithmeticInput.lean` moves, without changing their fully qualified names or
definition bodies:

- `LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff`;
- `NativeArithmetic.principalIndicator`;
- `NativeArithmetic.psiSum`;
- `NativeArithmetic.psiError`;
- `NativeArithmetic.RawCharacterEstimate`.

The last four retain the namespace prefix
`AttackOnZeta.Zeta3Framework.NativeArithmetic`.
The preserved sharp donor now imports the shared definition file and does not
redeclare `twistCoeff`. The legacy `Zeta3Framework/NativeArithmetic.lean` imports
the same file, retains its old sharp-donor import and old standing axiom for
compatibility, but no longer lies on the selected soft-A import path.

This extraction preserves the historical predicate comparison recorded in
[AHVRPNT_PROVENANCE.md](AHVRPNT_PROVENANCE.md). It does not attach
`AHVR.PrimeReconstruction.rawCharacterEstimate_of_importedFormula`, nor discharge
that provider's `ArithmeticHilbertVectorResolvent` hypothesis. The historical
public sharp-reconstruction capstone has a different type. The current work
neither identifies that capstone with the raw estimate nor claims a completed
historical-provider application.

## 5. Retained foundations and further native work

The complete Beukers analytic kernel remains source-attached. Its polynomial,
calculus, integration and measure-theoretic foundations still use Mathlib.
The exact finite LCM/psi identity also remains the existing Mathlib theorem.
The actual Riemann-zeta identification remains explicit.

The import inventory records direct project imports, not a measured total of
Mathlib's transitive modules. Removing an unused direct import may leave its
module reachable through another foundation. No build-time or cache-size
improvement is claimed before measurement.

The useful next native replacements have explicit boundaries:

| Remaining edge | Required replacement |
| --- | --- |
| Historical AHVR provider application | Import the pinned provider, identify its literal arithmetic predicate with this preserved predicate, and apply its raw-estimate theorem under the exact AHVR hypothesis |
| A weaker historical sharp-statistic input, if selected later | Prove its own transfer to the cofinal psi or denominator contract; the new receiver avoids demanding a full all-index raw square-root estimate |
| Retained finite `log(lcm) = psi` identity | Supply a native finite arithmetic proof with the same literal LCM and Mangoldt sums, if removing this Mathlib dependency is wanted |
| Further Beukers analytic reduction | Supply actual native polynomial/integral identities with the existing signatures; an unrelated prime-distribution assumption does not replace these proof bodies |

## 6. Native check and evidence boundaries

`NativeWorkCheck.lean` imports the existing `SoftAWorkCheck` gate. It additionally:

1. Checks the exact cofinal receiving signature and concrete AHVR adapters.
2. Requires the generic receiver and parameterized AHVR composition to have
   no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.
3. Requires the old mixed-provider input, StrongPNT envelope adapter,
   retained-Beukers axiom, legacy principal-estimate axiom and sharp-donor axiom
   to be absent as declarations from this target's imported environment.

The inherited gate still requires exactly the selected `SoftA.AHVRPNT` project
axiom in each of the three closed endpoints. An unexpected axiom, including
`sorryAx`, fails the target.

The separate arithmetic-compatibility check imports the two modified legacy
modules together with the selected soft-A assembly. It checks that relocating
the shared declarations preserves old imports without duplicates or type drift.
Those legacy imports are deliberately confined to the compatibility target;
they do not enter `NativeWorkCheck` or the selected theorem's source path.
Its result is recorded independently from the selected proof check.

The expected new completion marker is:

```text
ZETA3_NATIVE_RECEIVER_NATIVISATION_CHECK_COMPLETE
```

Only a matching worker result can establish this candidate's native work pass.
Publication and immutable request acknowledgment do not establish queue state,
execution, or success. No assistant-local Lean or Lake execution is used.
A native work pass remains separate from final certification, database admission,
or a published theorem binary.
