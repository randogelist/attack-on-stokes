# secondgen-fdsp — isolated FDSP PreLean package

Toolchain: Lean 4.33.0  
Native worker candidate: leaner-e-02  
Status: source prepared; native build not yet observed.

This package is deliberately separate from `secondgen/`. The core
P-ADMISSION package does not acquire the FDSP parent dependency or its
transitive package closure.

## Libraries

- `SecondgenFdspBoundary`: source-grounded parent FDSP2 boundary coefficient
  adapter.
- `SecondgenFdspOsculating`: shared-parameter curve composition and
  iterated-derivative response interface; imports the boundary adapter.

## Targets

- `SecondgenFdspBoundary`
- `SecondgenFdspOsculating`

The osculating module defines the composition and response objects only.
It does not prove that a nonzero osculating response exists for every
arithmetic relation, nor that numerical relations lift to FDSP germ
relations.

## Dependencies

Both `NativeMathlib433` and `IrrationalityOperator` are pinned as local
path dependencies in `lake-manifest.json`. The latter contains the parent
FDSP2 source modules used by the adapter.

No Lean/Lake build or kernel check has been run.
