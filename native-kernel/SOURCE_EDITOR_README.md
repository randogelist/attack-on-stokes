# ZETA7 C source editor / recursive closure collector

## Goal

This C11 tool starts from both public ZETA7 Lean entry points,
`SelfContainedZeta7` and `Zeta7Spine`, follows every ordinary Lean
`import` and `public import` recursively, and copies each resolved source
module into a new output directory while preserving its dotted module path.

It also supports reviewed exact-text replacements on copied modules. This
is the editing surface for the Mathlib-to-native migration. Repository source
files are never modified.

## Files

- tools/zeta7_source_editor.c — C11 implementation; local GCC strict build
  and synthetic closure/edit tests passed (see C_LOCAL_BUILD.md).
- zeta7-source-editor.tsv — entry modules, module roots, and package metadata.
- tools/run_zeta7_source_editor.ps1 — Windows PowerShell 5.1 launcher.
- SOURCE_EDITOR_README.md — operation and safety contract.

## Resolver map

ROOT records point above each namespace directory. The resolver converts
`A.B.C` to `A/B/C.lean` beneath that source root. The map includes the
self-contained ZETA7 package and the vendored Mathlib, Aesop, Batteries,
ImportGraph, LeanSearchClient, Plausible, ProofWidgets and Qq source roots.

Lean toolchain namespaces Init, Lean, Std, Lake and Compiler are classified
as compiler-provided and are recorded in core-imports.tsv rather than copied.
Unknown namespaces or missing source files stop completion and are recorded
in unresolved-imports.tsv. The bundled lean-toolchain fixes the compiler
version for these external compiler-provided modules.

The scanner follows ordinary Lean import and public import commands. Files
opened through include_str/include_bytes, generated imports, macro-generated
module names and external resources must be added explicitly as COPY records
until a dedicated resolver is added for those forms.

## Text editing

Optional EDIT records apply exact string replacements to copied modules.
Each rule is scoped to one module or the wildcard and every replacement count
is recorded in edits.tsv. There are no EDIT records in the initial map.
Do not use broad substitutions for mathematical declarations. Prefer
reviewed, exact, narrowly scoped replacement rules and preserve originals.

The import closure is computed after edits are applied, so a reviewed
replacement import is resolved from the same ROOT map. If its namespace is
not mapped or its source file is missing, harvesting stops as unresolved.

## Output

The tool refuses to overwrite an existing output directory. It creates:

- copied .lean files at their original module paths;
- resources explicitly listed by COPY records;
- closure.tsv — module, source path, destination path and status;
- core-imports.tsv — imports supplied by the Lean toolchain;
- unresolved-imports.tsv — unresolved source modules;
- edits.tsv — exact text edits and occurrence counts;
- bundle-status.txt — classification and counts;
- lean-toolchain and metadata/ package provenance;
- generated lakefile.toml and an empty lake-manifest.json.

The generated Lakefile exposes configured namespaces as local libraries.
No remote Lake package is added. A successful harvest is not a compilation
claim: use an explicitly assigned native E worker to build the exact entry
target after harvesting.

Recursive copying of Mathlib sources is source-closure harvesting, not
Mathlib independence. It precedes nativization. The next stage replaces
Mathlib-dependent modules with reviewed core-only modules, reruns the tool,
and verifies that the final Mathlib import inventory is empty.

## Build and run

The C program has passed a local GCC 14.2.0 C11 strict-warning compile and
synthetic source-closure tests. This is C-tool evidence only; it is not Lean
or Lake evidence. The source remains available for independent Windows
compilation.

From the full repository checkout, use Windows PowerShell 5.1:

    .\native-kernel\tools\run_zeta7_source_editor.ps1 -OutputDirectory "selfcontained zeta 7/source-closure"

The launcher finds an installed MSVC, Clang or GCC C11 compiler, compiles
the C editor into a temporary directory, runs it, and removes only that
temporary compiler output. It does not install compilers, run Lean/Lake,
modify source files, or overwrite an existing bundle. Select a fresh
OutputDirectory for each changed source/map revision.

## Boundaries

The scanner recognizes top-level import and public import statements,
supports nested block comments and line comments, and ignores strings while
detecting imports. It does not infer non-import resources or compiler macro
generated paths. Add such files explicitly as COPY records. The closure
inventory distinguishes source modules copied from modules supplied by the
pinned Lean toolchain.
