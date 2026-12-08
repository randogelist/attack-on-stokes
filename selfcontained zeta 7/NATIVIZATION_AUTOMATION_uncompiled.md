# ZETA7 automated native migration — uncompiled

The strong conditional closure and four RE inputs are unchanged. This
static tool extends the existing C source editor with a pinned dependency
worklist, project donor register and candidate staging, using the existing
`ci/copy_lean_closure.py` scanner. No Lean, Lake, kernel audit, hashing,
network retrieval, CI submission or provider-pin change is performed.

## Run

From the full checkout, with Git and Python 3.11+:

```powershell
python -B ".\native-kernel\tools\zeta7_nativize.py" --ref HEAD
```

This prints the resolved source commit, actual local import graph, direct
external import names/sites, per-root transitive blockers, downstream impact,
N01–N07 worklist, and donor imports. HEAD is resolved to one commit. Source
bytes come from Git, not the dirty working tree.

For a separate fresh source bundle, the same entry point takes `--out`:

```powershell
python -B ".\native-kernel\tools\zeta7_nativize.py" --ref HEAD --out ".\zeta7-native-bundle"
```

It collects exact reachable Lean source and literal compile-time inputs,
preserves package options and vendored licenses, and rewrites only the
foundation source directory to the bundle-local path. Original configuration
and proof documentation accompany the output. It does not overwrite existing
directories. A completion marker appears only after byte readback; missing
imports, resources, or unexpected config block completion. No remote Lake
dependency is introduced. The existing C header scanner can optionally be
supplied as a precompiled library using `--c-scanner`.

The output is **source-native, not Mathlib-independent** while external
dependencies remain. The `--require-core-only` static gate refuses such a
graph. Neither the source bundle nor a core-only import graph proves anything.

## Reviewed candidate recipe

Store a tracked JSON file with this schema and pass its repository-relative
path with `--recipe`. Each replacement is a whole-module candidate (never
a broad textual search/replace):

```json
{
  "schema": "zeta7-native-replacement-v1",
  "replacements": [
    {
      "module": "Zeta7Spine.PolynomialLattice",
      "reviewed_ref": "EXACT_EXISTING_40_CHARACTER_COMMIT",
      "candidate_path": "native-kernel/candidates/PolynomialLattice_uncompiled.lean",
      "review_note": "Explain preserved statements and discharged dependencies."
    }
  ]
}
```

The current source bytes must equal the exact reviewed baseline; a stale
recipe, duplicate module, no-op, missing candidate or obvious sorry/axiom
tokens are rejected. The protected public wrapper and root modules cannot
be replaced by this transaction. Candidate bytes are staged only into a new
bundle, with a recomputed graph and a record of each replacement. The
default recipe is empty. The eventual standard-zeta interface migration
requires separate review; the tool cannot check statement equivalence.

The already-pinned `Zeta7Native` core package is an eligible local module
root. Zeta-three donors are surfaced as proof patterns, not imported
automatically or represented as core-only. The first job is to prove the
scaledEval/rational evaluation identity, then the native rational lattice
floor. Native reals, log/exp, determinant, Bernoulli, standard zeta
identification and the RE-preserving B11 assembly remain mathematical work.

## Limits

The scanner recognizes literal source imports and literal include_str /
include_bytes paths, not all metaprogram-generated inputs or elaborated
declaration dependencies. The static bundler and generated Lake layout have
not yet been verified on the full production source. No compiler has been
assigned for this work. A separate exact E-worker request and declaration/
axiom verification are required. No final certification or !NATIVE! marker
is claimed.

## Automatic declaration-level donor discovery

Use the existing planner with the optional `--discover-donors` switch:

```powershell
python -B ".\native-kernel\tools\zeta7_nativize.py" --ref HEAD --discover-donors
```

The index scans the tracked native kernel, zeta-three native assembly,
original zeta-seven spine and irrationality operator in the same resolved
source commit. It ranks lexical identifier and concept matches, reports
imports, checks the native-kernel import graph for core-only candidates,
excludes byte-identical copies, and skips work-check/obvious flagged sources.
The output is a suggestion register, not a declaration-level dependency audit
or an equivalence proof. Private declarations and unresolved/missing source
are not silently admitted. Run the independent static regression using
`python -B native-kernel/tools/test_zeta7_donor_index.py` from the repository.
The full production index and new Lean sources remain uncompiled.

## Isolated target profiles

The planner now accepts `--profile original|series|identification|standard-adapter`.
The original remains the default. The other three use the reviewed tactic
narrowing recipe by default, select one exact root, and generate project library
roots/globs only for the reachable project modules. The original source wrapper
and original package configuration are not modified. The series bundle fails
closed if its collected graph still reaches Mathlib.NumberTheory.LSeries.RiemannZeta;
identification and standard-adapter bundles require that dependency.

Example from a full checkout, source-only:

```powershell
python -B ".\native-kernel\tools\zeta7_nativize.py" --ref HEAD --profile series --discover-donors --out "E:\z7n\series-candidate"
````

The named module targets are recorded in the source closure and plan JSON.
Unreachable staged replacements are recorded separately. The series profile
cannot substitute for the original-interface adapter's work check. Its reduced
source graph is not proof of equivalence or Mathlib independence. No compiler
execution is performed by these profiles. The generated Lake layout is
statically checked, not yet validated by Lean/Lake.
