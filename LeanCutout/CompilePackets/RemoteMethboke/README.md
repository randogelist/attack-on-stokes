# Periodic Methboke endpoints

This packet checks two theorems named in the [Methboke showcase](https://github.com/randogelist/Methboke/tree/fb78468d9a9e3b6586b06b3461d485a4127a37e3#showcase-register). Both statements concern the periodic three-dimensional Navier–Stokes equations at positive viscosity. Each selector checks the complete theorem type and prints its axioms.

| Selector | Statement |
| --- | --- |
| METH01 | `Weak_Fourierman_B` starts with a smooth solenoidal mean-zero datum and a specified maximal classical trajectory. It assumes that the integral of the squared full Fourier enstrophy is finite on the open interval ending at the smaller of the maximal lifetime and the physical cutoff. It concludes that the lifetime is infinite and gives a global smooth velocity and normalized pressure agreeing with the original pair throughout the trajectory. |
| METH02 | `EHRENFEST_OBSTRUCTION` derives `¬ NSE_B ν` from `StoppedCommutatorBound ν` at positive viscosity. The bound assumes a smooth datum and scalar stopped-drift estimates on its canonical Galerkin paths. The theorem leaves existence of that witness open. Here `NSE_B ν` asserts existence of a global smooth pair for every smooth solenoidal mean-zero datum. |

The periodic spectral-nonrigidity root already has selector [FG08](../PeriodicFDSN/DumpEndpoints/FG08/Check.lean). It gives `Family ν T u p F` for every admissible preterminal `Seed ν T u p F`. The seed is a hypothesis.

The [source register](sources.tsv) pins the 314 modules in the union of the two import closures to their Git blobs in Methboke revision `fb78468d9a9e3b6586b06b3461d485a4127a37e3`. All 314 are retained cutout files. Nineteen come from an earlier cutout with matching upstream bytes. Staging checks each file and the pinned Lake lock. The package uses Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. It shares the periodic Methboke cache namespace.

From the repository root, with the pinned Lean and Lake on `PATH`, run

```sh
work=$(mktemp -d)
python3 LeanCutout/CompilePackets/RemoteMethboke/packet.py "$work/methboke"
lake -d "$work/methboke" build
```

Leaner compiled both selectors at the pinned revision and restored all 316 project modules into a fresh Lake workspace with rebuilding disabled. A separate Lean import checked the exact types again. Both declarations depend on `propext`, `Classical.choice`, and `Quot.sound`.
