# ZETA7 C source editor / recursive closure collector

## Goal

This C11 tool starts from the public ZETA7 Lean entry points, follows the Lean
import graph recursively, and copies every resolved imported source module
into a new output directory while preserving its module path.

It also supports reviewed exact-text edits to copied files. That is the
editing surface for the later Mathlib-to-native migration. Repository source
files are never modified.

## Files

- tools/zeta7_source_editor_uncompiled.c — C11 implementation.
- zeta7-source-editor.tsv — entry modules, module roots, package metadata.
- tools/run_zeta7_source_editor.ps1 — Windows PowerShell 5.1 launcher.
- SOURCE_EDITOR_README.md — operation and safety contract.

## Resolver map

The map defines local ZETA7 roots and vendored source roots for Mathlib,
Aesop, Batteries, ImportGraph, LeanSearchClient, Plausible, ProofWidgets
and Qq.

Lean toolchain namespaces Init, Lean, Std, Lake and Compiler are classified
as compiler-provided and are not copied by default. They are listed in
core-imports.tsv. The full import graph is otherwise followed recursively.
Unknown namespaces or missing source files stop completion and are recorded
in unresolved-imports.tsv. Add a ROOT record only after locating the exact
source root.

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

The import closure is computed after the explicit edits are applied, so a
reviewed replacement import is resolved from the same ROOT map. If its
replacement namespace is not mapped, harvesting stops as unresolved.

## Output

The tool refuses to overwrite an existing output directory. It creates:

- copied .lean files at their original module paths;
- resources explicitly listed by COPY records;
- closure.tsv — copied module, source path and destination path;
- core-imports.tsv — imports supplied by the Lean toolchain;
- unresolved-imports.tsv — unresolved source modules;
- edits.tsv — exact text edits and occurrence counts;
- bundle-status.txt — classification and counts;
- lean-toolchain and metadata/ package provenance;
- generated lakefile.toml and an empty lake-manifest.json.

The generated Lakefile exposes every configured namespace as a local library.
No remote Lake package is added. A successful harvest is not a compilation
claim: use an explicitly assigned native E worker to validate Lake
configuration and build the exact entry target after harvesting.

The initial version does not claim that copying Mathlib sources makes the
result Mathlib-independent. Recursive copying is source closure harvesting,
which precedes nativization. The next stage is to replace Mathlib-dependent
modules with reviewed core-only modules, rerun the tool, and verify that the
final Mathlib import inventory is empty.

## Build and run

The C program is marked uncompiled until an explicitly assigned native
worker checks it. No C or Lean compilation is run in the assistant
workspace.

From the full repository checkout, use Windows PowerShell 5.1:

    .\native-kernel\tools\run_zeta7_source_editor.ps1 -OutputDirectory "selfcontained zeta 7/source-closure"

The launcher finds an installed MSVC, Clang or GCC C11 compiler, compiles
the C editor into a temporary directory, runs it, and removes only that
temporary compiler output. It does not install compilers, run Lean/Lake,
modify the source files, or overwrite an existing bundle. Select a new
OutputDirectory for each source/map revision.

## Boundaries

The scanner recognizes top-level import and public import statements,
supports nested block comments and line comments, and ignores strings while
detecting imports. Dynamic imports, macro-generated module paths and resource
files not listed in COPY records are not inferable from import declarations;
add such files explicitly to the map. Standard-library imports are delegated
to the pinned Lean compiler unless their exact source roots are explicitly
mapped.
