# Soft A-Tier replacement map

This register distinguishes two separate operations:

1. replacing a selected Soft-A wrapper by an explicit-input theorem root; and
2. importing the compiled root through a symlinked `.olean` library after the
   original package proof sources are hidden.

The second operation verifies source-free compiled reuse. It cannot remove a
research axiom already present in a theorem's kernel dependency closure.

## Strict replacement surfaces

| Historical selected surface | Strict parameterized import | Replacement boundary |
| --- | --- | --- |
| `Zeta3Native.SoftA` closed ζ(3) wrappers | `OddZetaConditional.NativeImports.Zeta3` | Raw or sharp provider remains an explicit theorem argument. The ordinary native dependency audit has passed; the source-free mirror is separate. |
| `SoftATierGrandRHClosure` selected formal properties and capstones | `LanglandsAssembly.NativeImports.GrandRH` | `GRAND_RH_PLUS`, or the Dedekind transfer package and Dedekind-RH proof, remain explicit. |
| `SoftATierGrandRHArithmeticClosure` selected arithmetic bridge and capstone | `LanglandsAssembly.NativeImports.Arithmetic` | The family, arithmetic bridge package, exact coverage, analytic equivalence package, and Grand-RH-plus proof remain explicit. |
| `SoftATierPoissonLelongArithmeticClosure` selected global/local adapters and capstone | `LanglandsAssembly.NativeImports.PLSI` | Global and local adapters, local-zero domination, and the Grand-RH-plus proof remain explicit. |
| `SoftATierUniversalClosure` selected Universal/Grand capstones | `LanglandsAssembly.NativeImports.Universal` | Cross-family forward conditions and the Dedekind or Grand-RH proof remain explicit. |
| `SoftATierGrandRHInvestigation` route closure and certificate | `LanglandsAssembly.NativeImports.DedekindRoutes` | One of four forward routes and the Dedekind-RH proof remain explicit. The copied QQRH/Riemann and selected Dirichlet extensions are excluded. |
| `ATierableDirichletGRHIdentities` selected copied identity package | `LanglandsAssembly.NativeImports.DirichletGRH` | The complete identity package and any RH-to-GRH lift or HVR adapters remain explicit. The selected `identities` axiom is excluded. |
| `SoftATierClosureContract` selected investigation package and projections | `LanglandsAssembly.NativeImports.ClosureContract` | The forward-condition package and Dedekind-RH proof remain explicit. |
| `SoftATierExactPLSIMasterClosure` selected exact master package and capstone | `LanglandsAssembly.NativeImports.ExactMaster` | Cayley identities, Langlands family, HVR, AHVR, AHVRPNT, all global/local adapters, Satake data, arithmetic realization, coverage, analytic equivalence data, and Grand-RH-plus remain explicit. |

The strict umbrella is:

```lean
import LanglandsAssembly.NativeImports
```

The default package aggregate `import LanglandsAssembly` now resolves to the
same strict surface. Historical selected wrappers are available only through
explicit imports such as `LanglandsAssembly.LegacySoftATier` or
`LanglandsAssembly.FullAudit`.

## Not removable by a symlink

The following declarations are not promoted merely by importing their compiled
objects through a symlink:

- the copied endpoint inhabitants in `ATierableAxiomEndpoints`, including
  QQRH, HVR, AHVR, AHVRPNT, and selected Dedekind-RH axioms;
- `ATierableDirichletGRHIdentities.identities`;
- `SoftATierExactPLSIMasterClosure.exactMasterBridgePackage`;
- selected bridge inhabitants such as
  `SoftATierGrandRHArithmeticClosure.arithmeticBridgePackage`;
- selected PLSI packages such as
  `SoftATierPoissonLelongArithmeticClosure.plsiArithmeticBridgePackage` and
  `equivalenceExtension`;
- the Riemann extension in `SoftATierGrandRHInvestigation`, because its formal
  property constructor consumes the copied QQRH endpoint;
- any closed theorem whose `#print axioms` output contains one of those names.

An `.olean` file preserves the theorem's type, body or opaque constant, and
transitive axiom dependencies. The source-free mirror therefore rejects every
nonstandard axiom rather than treating source hiding as evidence promotion.

## Mirror protocol

Each manifest under `mirrors/` fixes:

- one source package and Lake target;
- one compiled module to import;
- the package source roots that must be hidden;
- the declarations whose complete kernel dependency closures must be audited;
- one completion marker.

The native worker then:

1. validates the selected module's transitive local source-import graph and
   rejects every module component beginning with `SoftATier`;
2. builds the exact target at the pinned source commit;
3. symlinks `.lake/build/lib/lean` to an isolated mirror path;
4. removes the original project library path from `LEAN_PATH`;
5. moves the declared proof-source roots out of the package checkout;
6. imports the selected module from the symlinked compiled library;
7. rejects `sorryAx` and every axiom except `propext`, `Classical.choice`, and
   `Quot.sound` throughout each declaration's transitive kernel closure.

A successful mirror run establishes a scoped source-free native work pass for
that exact source, module, declaration list, worker, run, and attempt. It is not
final certification, database admission, or published binary supply.

## Current state

- ζ(3) strict interface: ordinary native dependency work pass recorded;
  source-free mirror submitted.
- Grand-RH structural interface: source-free mirror submitted.
- Grand-RH arithmetic interface: source-free mirror submitted.
- PLSI/Ramanujan interface: source-free mirror submitted.
- Universal/Grand interface: source-free mirror submitted.
- Dedekind route interface: source-free mirror submitted.
- Dirichlet-GRH identity interface: source-free mirror submitted.
- Closure-contract interface: source-free mirror submitted.
- Exact-master interface: source-free mirror prepared for submission.
- Strict Langlands umbrella: source-free mirror submitted at common source
  revisions over representative roots from the strict surfaces.

Historical Soft-A source files are retained for provenance and bridge research.
New callers should prefer the strict imports above whenever their required
premises can be supplied explicitly.
