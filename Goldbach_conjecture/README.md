# Strong Goldbach investigation

Local research scope: strong (binary) Goldbach, with explicitly admitted A-Tierable source endpoints. This is a supporting research folder; it does not change the repository's frozen MMSM/GGH goal.

## Exact target

Every even natural number N >= 4 is a sum of two primes. See `GoldbachConjecture.FiniteCore.StrongGoldbach`.

## Source layout

- [A_TIER_AXIOMS.md](A_TIER_AXIOMS.md): provenance, admitted inputs, and remaining obligations.
- [ExistingEndpoints.lean](GoldbachConjecture/ExistingEndpoints.lean): reuse the existing Langlands axiom declarations by exact typed aliases, not fresh duplicate axioms.
- [RawPrimeEstimate.lean](GoldbachConjecture/RawPrimeEstimate.lean): concrete historical character-PNT interface, with no premise-free inhabitant asserted.
- [FiniteCore.lean](GoldbachConjecture/FiniteCore.lean): literal prime-pair target, finite weighted count and parity energies.
- [Investigation.lean](GoldbachConjecture/Investigation.lean): conditional proof route, with the exact finite parity identity admitted temporarily and the positive gap kept as a hypothesis.
- [GoldbachConjecture.lean](GoldbachConjecture.lean): aggregate import.

## Dependency chain

    literal sharp AHVRPNT (existing standing axiom)
      + character-wise raw PNT (historical conditional endpoint)
      + optional H_XY / Cayley / HVR / Dirichlet identity tools
      -> missing uniform binary prime-correlation estimate
      -> strict parity gap
      -> weighted Goldbach count > 0
      -> prime pair
      + effective finite-base overlap
      -> StrongGoldbach

The arrows preceding the strict parity gap are research obligations, not proved implications. H_XY and Cayley equivalences do not alone imply Goldbach. The paired-Jacobsthal route is separately indexed as an alternative.

## Work status

Prepared source only; no Lean, Lake, kernel audit, native work pass, or certification has been performed for this folder. The package uses the sibling LanglandsAssembly source and the pinned Mathlib foundation. Its Lake manifest and native build integration are not yet generated or verified; a later explicitly authorized E: worker check must resolve the package lock and exact target. No execution request is submitted.

Source baseline: [attack-on-stokes@96c00e2177e89b5e6464c32b3820f2a85596110b](https://github.com/randogelist/attack-on-stokes/tree/96c00e2177e89b5e6464c32b3820f2a85596110b); [attack-on-goldbach@acfc8dba3d56161dc6031d6d849550a944bdb3f7](https://github.com/randogelist/attack-on-goldbach/tree/acfc8dba3d56161dc6031d6d849550a944bdb3f7). No project-goal or workflow-provider pin change.

## Eventual Goldbach conditional formal-closure candidate

[Spine and axiom boundary](EVENTUAL_STRONG_GOLDBACH_SOFT_A.md) · [literal quarter-scale arithmetic](GoldbachConjecture/QuarterScaleArithmetic.lean) · [parameterized receiving theorem](GoldbachConjecture/QuarterScaleReceiving.lean) · [soft-A axiom adapters and capstone](GoldbachConjecture/EventualGoldbachAxioms.lean) · [prepared axiom audit](GoldbachConjecture/EventualGoldbachAudit.lean).

The quarter-scale minor-arc margin remains an explicit open input. The capstone assumes covered Universal RH and does not require finite-base overlap. Prepared source only, not a native work pass.
