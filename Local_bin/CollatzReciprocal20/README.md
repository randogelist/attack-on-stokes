# Collatz reciprocal summability at exponent 20

## HistogramBound work check

The first target is `+CollatzReciprocal20.Spine.BXM28:leanArts` on Leaner-03.
This is source for a native work check. No compiler result is assumed.

* `Core` contains the short orbit definitions and parity lift shared with the downstream argument.
* `Word` expands the reversed parity word as an integer numerator and reindexes one full period by words and starting classes.
* `OffsetTransport` converts each of the two cell counts. The map on residues is v ↦ 2^t v + 3^h modulo 3^(h+1).
* `BXM28` gives the exact identity `offsetVariation_eq`, an equivalence with the dyadic test and the implication `histogram_of_bxm28` from the single exponent 100011.

BXM (28) is a statement about words alone. It still needs its decay proof. No global axiom supplies the estimate.
The original proposition in `Spine/Statement.lean` is unchanged. The separate downstream module `CollatzReciprocal20.main` contains the candidate reduction to reciprocal summability. It is outside this focused check.

The paper argument in `Paper/BXM_r5.txt` and `Paper/Derivation.md` is distinct from the Lean work. The original source snapshot is 0b2bd13272930c8a9881577f92f08287b3b83b9f. The support files were copied from Local_bin/Collatz/EndpointLimits. Use Lean 4.33.0 and the repository NativeMathlib433 foundation specified by the manifest. Workflow reference d6e45427d42404ef1dc0b6e3962c917522965e30.
