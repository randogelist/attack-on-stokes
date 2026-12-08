# KX05 — full-code polynomial exclusion

Status: conditional provider native work pass at the exact aligned source pin.
No independent KX05 mathematical subcondition remains. The upstream KX04
countable-polynomial-fiber hypothesis remains essential; this is not an
unconditional proof of KX05Endpoint K or of KINGS_THEOREM.

## Frozen public interface

```lean
theorem kx05_endpoint_of_fibers
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (h₄ : KX04) : KX05Endpoint K
```

Fully qualified name:
`NumberTheory.FrontdoorSpecialisation2.Kings.kx05_endpoint_of_fibers`.

Public module:
`FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.CONDITIONAL_SUB_PACKAGE_MAIN`.

KX05Endpoint K is definitionally CoarseFullCodeIndependence K. The provider
counts the polynomials over K via the coefficient injection into finitely
supported functions, embeds each nonzero polynomial into complex
coefficients, unions the KX04 zero fibers, and proves algebraic independence
on the complement. It does not assume algebraic independence or the final
theorem. The coarse receiver performs the subsequent real-parameter transfer
using the KX01 admission condition.

Supply edge: KX04 -> KX05Endpoint K -> KX07.
KX06 is independent of this proof. No new proof or alias is required to
consume the existing provider.

## Integrated native work evidence (historical exact source)

- Source: `001addc342623d56af9a06446eab49a46333918a`
- Package: `Irrationality-operator`
- Target: `+FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.Aligned_Target_Theorem:leanArts`
- Request: `kings-aligned-001addc3-e02-r1`
- Worker: `leaner-e-02` (Leaner-02, slot 02)
- Run: [48172990273, attempt 1](https://github.com/randogelist/test/actions/runs/48172990273/job/147855671603)
- Native build finished: 2026-12-08T22:10:10.592425+00:00
- Native exit code: 0

The retained job log explicitly records all five KX05 modules:

```text
[3517/3540] Built ...KX_UNIFORM_POLYNOMIAL_EXCLUSION.«main-endpoints».Endpoint
[3521/3540] Built ...KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_01.PolynomialCountability
[3534/3540] Built ...KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_02.FullCodeExclusion (warning marker)
[3535/3540] Built ...KX_UNIFORM_POLYNOMIAL_EXCLUSION.«main-endpoints».ConditionalProvider
[3536/3540] Built ...KX_UNIFORM_POLYNOMIAL_EXCLUSION.CONDITIONAL_SUB_PACKAGE_MAIN
[3540/3540] Built ...Aligned_Target_Theorem
Build completed successfully (3540 jobs).
```

Direct source readback at `d03a17827d5a534da46ce462f13017ea902ae484`
found all five KX05 modules and the aligned receiver/capstone byte-for-byte
unchanged from the compiled source. This is a source comparison, not a new
work pass or a complete dependency audit. The warning marker in the successful
FullCodeExclusion build is retained in this record; no separate warning analysis
or certification is claimed.

Classification: integrated conditional native work pass at the original pin.
Not a standalone native request, final certification, database admission,
published binary, or discharge of KX04. No new compilation was submitted.
