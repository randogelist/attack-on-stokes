# Original unconditional ζ(3) proof

This isolated package preserves the original Liu–Zhang–Zhi Apéry–Beukers
formalization and the recovered `Zeta3Anchor.Certified` wrapper.

## Exact endpoints

- `zeta_3_irratoinal : ¬ ∃ q : ℚ, (q : ℂ) = riemannZeta 3`
  (the upstream spelling is retained).
- `Zeta3Anchor.ZETA3_IRRATIONAL : Irrational Zeta3Anchor.zetaThree`.
- `Zeta3Original.ORIGINAL_ZETA3_IRRATIONAL` is a named integration alias.
- `Zeta3Original.ORIGINAL_ZETA3_RIEMANN_NO_RATIONAL` is the complex-value alias.

The real constant is the literal convergent series
`∑' n : ℕ, 1 / ((n : ℝ) + 1)^3`; the recovered bridge identifies it with
the actual Riemann zeta value at three.

The original proof and recovered wrapper have no AHVR premise. The alternative
framework spine is tracked separately in `../zeta3-framework/` and must not be
imported into this baseline.

## Provenance and foundation

| Component | Exact source |
| --- | --- |
| Original proof | ahhwuhu/zeta_3_irrational at e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1 |
| Lean | leanprover/lean4:v4.18.0 |
| Mathlib | aa936c36e8484abd300577139faf8e945850831a |
| PrimeNumberTheoremAnd | 5365476bb7e0988aaeb959174f4a06734f34bb6c |
| Recovered wrapper | ZETA3_ELEMENTARY_ANCHOR_SERIES_v0_7_1_FIX1.zip, Zeta3Anchor/{Elementary,RiemannBridge,Certified}.lean |

All eight upstream Lean files and the three wrapper files are preserved as
retrieved. The upstream Apache 2.0 license is retained in `LICENSE`.
The original package configuration, dependency manifest and README are retained
in `provenance/`.

Packaging-only changes: pin the two direct Git requirements explicitly, omit
documentation generation and declaration-report tools and their exclusive
dependencies, and declare the wrapper and work-check libraries. The ten retained
dependency revisions are unchanged from the upstream lock. The package remains
on Lean 4.18; this is not a Lean 4.33 migration.

The other recovered archive modules describe alternative reconstruction work.
They are outside this baseline's import closure.

## Native test

Package: `attack-on-zeta/zeta3-original`

Target: `+Zeta3Original.WorkCheck:leanArts`

Assigned worker for this submission: `leaner-e-08` (native E-backed Leaner-08).

`WorkCheck` compiles the original endpoint and recovered wrapper, prints their
transitive axiom dependencies, and fails if a target uses anything beyond
`propext`, `Quot.sound`, and `Classical.choice`. This is a target-specific
check; unrelated declarations elsewhere in a dependency do not establish the
axiom dependencies of this theorem.

The native controller must find the persistent Lean 4.18 installation and
compatible compiled Mathlib imports on E. Missing infrastructure is a preflight
obstruction, not a theorem failure. Source preparation and request publication
do not assert a native pass. Native work-check acceptance is not final
certification, database admission, or a published binary.

## Original proof spine

Legendre-polynomial/integral identities → integer linear form → positive
Beukers integral → geometric bound → PNT denominator bound → irrationality.

The PNT-specific tail in `Zeta3Irrational/Basic.lean` begins at
`ε_N_def_of_pi_alt`, followed by `eventuallyN_of_le` and
`fun1_tendsto_zero`. Future substitutions must preserve this baseline and use
distinct endpoints.
