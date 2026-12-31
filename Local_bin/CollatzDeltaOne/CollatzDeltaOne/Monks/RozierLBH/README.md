# Collatz under Rozier’s Lower Bound Hypothesis

This PreLean r1 source overlay adds a single subdirectory under
[the existing Monks modules](https://github.com/randogelist/attack-on-stokes/tree/e2ed75a2b75bb5dc7da0238b241602d61593b07b/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Monks).
Paths inside the archive start at the repository root.

| Binding | Value |
|---|---|
| Repository | randogelist/attack-on-stokes |
| Source reference | e2ed75a2b75bb5dc7da0238b241602d61593b07b |
| Package | Local_bin/CollatzDeltaOne |
| Toolchain | leanprover/lean4:v4.33.0 |
| Native dependency | NativeMathlib433 |
| Primary module target | +CollatzDeltaOne.Monks.RozierLBH.main:leanArts |
| Namespace | CollatzDeltaOne.Monks.RozierLBH |

The existing package glob includes the new modules. The overlay contains
no toolchain, Lake configuration, compiled outputs or changes to earlier
modules. Use the existing native E worker environment for verification.

## Claim

```lean
theorem main (h : CX_LIT_LBH) : CollatzDensity.OrdinaryCollatz
```

[Hypothesis 2.3](https://arxiv.org/html/1510.01610v4#S2.Thmtheorem3)
is open. [Lemma 3.1](https://arxiv.org/html/1510.01610v4#S3.Thmtheorem1)
is Rozier’s implication. The full inequality is a theorem argument.
The first four modules give the direct proof with no Monks arithmetic
premise. The final module converts the conclusion to the ordinary
map and reuses the existing Monks converse for the arithmetic output.

| Source | Check |
|---|---|
| Spine/Statement.lean | Base-two units, uniform real constant, exception (1,1) |
| Spine/Orbit.lean | Fourth-power inequality and odd fraction at least 4/7 before descent |
| Spine/Entropy.lean | Positive gap and linear cost of a prefix with no drop |
| Spine/Descent.lean | Finite square deadline, strict descent, shortcut Collatz |
| main.lean | Ordinary Collatz, statement_proof, ordinary, arith and progression |

The included B-Tier text gives the derivation. The endpoint file includes
signature and axiom-report directives for a future native check. Inspect
the printed proposition and theorem types as well as the axiom lists.
A hypothesis supplied as an argument is absent from an axiom list.

Prepared source only. No native check or admission has been performed.
