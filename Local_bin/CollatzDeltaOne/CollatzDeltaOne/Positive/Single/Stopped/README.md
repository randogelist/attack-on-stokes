# One-site explicit Collatz density

The target throughout is `CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY` with the original constants in `Spine/Statement.lean`. The hypotheses of the earlier `Single.main` are unchanged. The declarations in this directory are candidates for native checking.

## What the proof uses

1. `Spine/Survival` counts fair words passing the pair barrier. The weights after four pairs are 1, 8, 27, 48, 42 for counts zero through four. The potential at count h after n pairs is (6/5)^h (100/121)^n. The proposed lower bound on survival is 92/1000.
2. `Spine/Law` defines the stopped mass as the infimum of decreasing finite tests. A word with fewer than j odd moves stays eligible until the next test. Every survivor has at least one paying residue modulo 3^j. The mean therefore has the same lower bound at every rank. `Spine/Rank` charges a newly reached rank to the corresponding inverse fiber. At horizon 16j the unfinished mass is at most (6 (3/4)^16)^j.
3. `Spine/Heavy` proves that every cut at depth at most QL meets the factor threshold. The bounded pivot meets all residue classes for ranks through 2^34 + 24 within this budget. Q is 2^40. The small-rank witness does not give a rank-Q witness.
4. `Spine/NC` sums the two local inequalities from the end of §21.5, for intercept zero only. The comparison center is the infimum over ranks at least Q. This suffices for the two signs used by `Single.main`. No identification of this center with the limit Γ is needed. The full uniform NC113 statement for both intercepts remains outside this deduction.
5. `Spine/Pairing` bounds the two contributions from retained and removed mass. `Transfer/Spine/Collision` derives the weighted collision estimate from arithmetic progressions and first moments. `Transfer/Spine/Projection` applies cyclic orthogonality and weighted Cauchy–Schwarz to the retained frequencies.

## Why the shorter schedule works

The full-depth construction in `../../Steering.txt` uses an initial string with Q(ℓ+1) odd departures. A path with exactly Q odd departures at depth 2QL has smaller weight than the target scale, as recorded by `window_factor_lt`. This calculation does not apply to the prefixed path.

At depth QL one can omit that initial string. In the exponent placement from sections 5–6 of the steering argument, take r = Q/2 and replace the stride 4L by 2L. Each group varies inside an interval of width strictly less than 2L. The phase multiplier is chosen after the base position is fixed, so the change of stride is absorbed by the unit multiplier. The largest exponent is then strictly below 2Lr = QL. In each block the first index remains available to choose the next low digits. The high-digit changes act independently.

`Transfer/Spine/Powers` translates the exponents into actual inverse words. `Digits` and `Rows` assemble the low and high choices. `Cover` shows that two copies of a law with normalized collision probability below two suffice to generate every block. The Cauchy–Schwarz argument applies to the sum of the law and its reflection about a prescribed target.

## Open formal obligations

`Transfer.main` has two mathematical arguments.

- `Steering.Laws` requires a family of exponent choices and low collision probabilities in each block. The moment construction, concentration argument, unit multiplier selection and congruence realization of the individual groups still have to supply those witnesses.
- `Steering.FourierPairingBounds (stopped (site h))` requires the actual decomposition of the stopped mass at one selected site. The prefix cuts, retained and discarded probability bounds, conditional moment and reciprocal weights, projection identity and the NC111 primitive transform estimate must be instantiated for those words.

The site is fixed before the Fourier bounds are requested. Neither of the two arguments is a declared axiom. An unconditional theorem needs both proofs. A successful build of these conditional statements would be a native work check only.
