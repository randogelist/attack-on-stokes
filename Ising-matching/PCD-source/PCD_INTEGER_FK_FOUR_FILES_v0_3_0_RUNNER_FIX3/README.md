# /mnt/data/PCD_INTEGER_FK_FOUR_FILES_v0_3_0_RUNNER_FIX3

FIX3 repairs the two reported `PCTheo.lean` proof errors and replaces the two
deprecated finite-sum lemma aliases. `PCInf.lean` (reported PASS by the user)
and all other Lean modules are unchanged. See `PATCH_NOTES.md` and `FIX3.patch`.

**Authoring validation: static only; not compiled.** Run `run.cmd` to check
against your existing native Lean 4.33.0 and cached Mathlib. The identification
theorem remains conditional on its explicitly stated FK facts.

## Current Windows command

```cmd
cd /d "%USERPROFILE%\Downloads" && tar.exe -xf "PCD_INTEGER_FK_FOUR_FILES_v0_3_0_RUNNER_FIX3.zip" && call "PCD_INTEGER_FK_FOUR_FILES_v0_3_0_RUNNER_FIX3\run.cmd"
```

---

## Inherited package documentation (including earlier revisions)

# PCD — integer FK, four-file source package, v0.3.0 / RUNNER_FIX2

**New Lean source is not compiler-tested. The physical identification theorem
has explicit, uninstantiated FK inputs. This is not an unconditional Lean
proof of a physical critical threshold.**

## The four requested files

| Number | File | Object |
|---|---|---|
| 1 | `PCD/PCInf.lean` | Actual integer-dimensional wired lattice; `pc_inf` as a set infimum |
| 2 | `PCD/PCTheo.lean` | Exact FK integer polynomials, finite quantile/root, diagonal and its limit `pc_theo` |
| 3 | `PCD/PCNumerics.lean` | Exact FK bisection specification with `R=m=n+2`; separate recovered uniform q=1,2,3 predictor and table |
| 4 | `PCD/PCIdentification.lean` | Proof source for convergence and `pc_inf = pc_theo`, given the explicitly listed FK facts |

`Main.lean` prints definitions, the full input structures, theorem types and
logical dependencies. `PCD/Q3*.lean` are unchanged supporting files from the
provided q=3 formula-rounding archive, not replacements for the four files.

The physical parameters are **positive integers**: `d q : Nat`, with `d >= 2`
and `q >= 1`. The fast-prediction grid is `3 <= d <= 11`, `q in {1,2,3}`.
Negative dimensions and q=0 are not physical cases. No complex dimensions or
noninteger q values are used.

## 1. Physical infimum

For the cube Lambda_R = [-R,R]^d intersect Z^d, its nearest-neighbor edge set
E_R, wired component count k_w(A), and event H_R(A) = {0 connected to boundary},

    Z_R(p) = sum_{A subset E_R} q^k_w(A) p^|A| (1-p)^(|E_R|-|A|)
    C_R(p) = sum_{A subset E_R, H_R(A)} q^k_w(A) p^|A| (1-p)^(|E_R|-|A|)
    W_R(p) = C_R(p) / Z_R(p)
    theta_wired(p) = inf_{R>=1} W_R(p)
    pc_inf(d,q) = inf { p in [0,1] : theta_wired(p) > 0 }.

The source constructs these configurations; it does not replace the physical
model by an arbitrary function W. The usual interpretation of theta_wired as
an infinite-volume wired one-arm probability follows from standard FK theory.
That measure-theoretic equivalence has not been formalized in this package.

## 2. Exact theoretical limit

    pc_root(d,q,R,m) = inf {p in [0,1] : W_R(p) >= 1/m}
    R(n) = m(n) = n+2
    pc_seq(d,q,n) = pc_root(d,q,n+2,n+2)
    pc_theo(d,q) = lim_n pc_seq(d,q,n).

The Lean definition selects the unique limit if a limit exists, and returns 0
otherwise. Its equality theorem proves convergence before selecting the limit.
It is NOT defined as pc_inf, and the proof is NOT definitional reflexivity.

With finite FK monotonicity and root existence, pc_root is the unique root in
(0,1) of the **integer polynomial in p**

    m C_R(p) - Z_R(p) = 0.

The probability-coordinate C_R(p) used here is not confused with the odds-
coordinate polynomial C_R(v) in the earlier notes.

## 3. Numerical meanings: do not mix them

**Exact FK estimator.** At stage n use R=m=n+2. Starting with [0,1], k exact
rational sign-bisections of the finite FK polynomial define `pc_bracket`; its
midpoint is `pc_estimate`. The interval width is exactly 2^(-k). Root enclosure
also uses monotonicity/root-sign facts. This width is an arithmetic error for a
finite root, NOT an error bound for the physical threshold.

For example, n=0,k=32 means R=2,m=2 and 32 bisections. This specifies a
computation; this release did NOT evaluate the large lattice polynomials, and
it does NOT report a numerical result for this example. The graph-polynomial
construction uses classical finite definitions rather than an optimized,
executable graph evaluator.

**Fast predictor.** The q=1,2,3 table in `ESTIMATES.txt` is the recovered calibrated
rational-susceptibility q=1,2 branch plus the original q=3 square-loop branch.
It has **no R,m settings** and is NOT claimed to equal a particular FK root.
Its one-expression integer selector is `uniformPrediction`.

The cross-branch coefficients and calibration are completely documented in
`FORMULAS.md`. In particular, pc_hat(3,1)=0.24881182 is a calibration input, not
an independently derived physical prediction. It does not enter Files 1, 2 or 4.

Recompute the table using the standard Python library:

    python tools/estimates.py

The authoring run checked all 18 q=1,2 displayed roundings with exact rational
interval arithmetic around the algebraic kappa. This is a Python arithmetic
check, NOT a Lean kernel certificate. q=3 was recomputed at 80 Decimal digits;
its pre-existing formula-rounding Lean sources are included unchanged and
were not recompiled here.

## 4. What the identification proof does and does not establish

The exact source theorem is:

    theorem pc_inf_eq_pc_theo
      (hf : FiniteFKFacts d q)
      (hs : FKSharpnessFacts d q) :
      pc_inf d q = pc_theo d q

FiniteFKFacts contains finite-interval strict monotonicity, existence of the
finite roots, and the all-open endpoint probability. FKSharpnessFacts contains
physical parameter validity, 0 < pc_inf < 1, and subcritical W_R(p) <= K_p/R^2.
The positivity of theta above pc_inf is **derived in the source**, not given
as an additional input.

No inhabitant of either input structure is supplied here. Full formalization
must construct those inhabitants for the concrete lattice, and connect the
finite-volume infimum to an independently formalized infinite-volume measure.
A clean `#print axioms` output would NOT discharge these explicit parameters.

The paper argument for the diagonal is supported by the established FK
sharpness theorem; see `IDENTIFICATION.md`. That is mathematical literature
input, distinct from numerical threshold data. The exact construction uses
no numerical literature calibration.

## Checking Lean on the user's existing installation

Run `run.cmd` from an extracted copy (it calls `check_native.cmd`). It uses the existing native
Windows Lean 4.33.0 and cached Mathlib; no downloads, Python, WSL or PowerShell
are invoked by this checker. It can be configured with `PCD_LEAN_EXE` and
`PCD_CACHE_BASE`. Outputs remain in the local `_lean_out` directory.

The checker has not been executed in the authoring environment. It stops on
the first compilation failure. A successful build reports source compilation
and conditional theorem checking, NOT unconditional FK closure.

See `STATUS.json`, `SOURCE_AUDIT.json` and `NUMERICAL_CHECKS.json` for the exact
validation record.

## RUNNER_FIX2 patch

The supplied FIX1 build log failed in `PCD/PCInf.lean` at the proofs of
`wiredGraph.symm` and `wiredGraph.loopless`. Their goals are `Std.Symm Adj`
and `Std.Irrefl Adj`, respectively. Each is a single-field structure.
FIX2 adds `constructor` before `intro` in both proofs.

Only `PCD/PCInf.lean` changes among the 17 Lean files. The other 16 are
byte-identical to FIX1. No definitions, theorem statements, FK hypotheses,
formulas, numerical entries, or radius/resolution schedules were changed.
The native runner and cache-selection logic are retained; only the package
identity/banner and CMD line endings are updated.

Validation is static only: this authoring environment has no Lean compiler
or Windows CMD runtime. FIX2 has **not** been compiled here, and a full
build pass is not claimed. The user's next run is the compiler test.
The conditional status of the physical identification is unchanged.

Copy into Windows Command Prompt after saving the ZIP in Downloads:

```cmd
cd /d "%USERPROFILE%\Downloads" && tar.exe -xf "PCD_INTEGER_FK_FOUR_FILES_v0_3_0_RUNNER_FIX2.zip" && call "PCD_INTEGER_FK_FOUR_FILES_v0_3_0_RUNNER_FIX2\run.cmd"
```

See `PATCH_NOTES.md` for the exact patch and `SHA256SUMS.txt` for file hashes.
