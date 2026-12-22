# URHCXReciprocal

Prelean · Discussion · 22 December 2026 · Lean 4.33.0

The entry point is `URHCXReciprocal/main.lean`. The namespace is `URHCXSpine.Reciprocal`. The previous `URHCXSpine` source tree and upstream notices are included. This source tree includes the dependency manifest for native work checks. Use the modular entry point here to avoid duplicate declarations from earlier standalone drafts.

## Evidence

This version is prepared for a native work check. A worker result requires separate evidence bound to its exact source commit. The sources contain explicit proof parameters. No complete arithmetic realization, proof of either conjectural arithmetic input, or proof of unconditional URH is claimed.

## Conditional statements

| Declaration | Conclusion | Data used |
|---|---|---|
| `urh_of_reciprocal` | `UNIVERSAL_RH U` | CX₁, CX_REC, the plan, forward mark readout, coefficient expansions, coding accuracy and pole growth |
| `reciprocal_of_urh` | `CX_REC rows` | URH, reverse readout, coefficient expansions, coding accuracy and regular growth |
| `urh_iff_reciprocal` | `UNIVERSAL_RH U ↔ CX_REC rows` | The two directions with CX₁ fixed |
| `full_iff_reciprocal` | The same equivalence for all genuine marks of a fixed independent index type | Also requires an identification of all those objects and their marks |
| `urh_iff_all_packets` | `UNIVERSAL_RH U ↔ CX_ALL rows` | Arbitrary row index type, without a countability assumption |
| `first_of_integer` | Right-side exclusion for the first nonabelian field | CX₁, the cubic integer condition, zeta factorization and the forward Mellin obstruction |
| `cubic_iff_first` | Equivalence of that integer condition and the first field law | Both Mellin directions and the factorization under CX₁ |
| `first_of_packet` | The same first field law from an included cubic row | CX₁, CX_REC, factorization and detection for that row alone |

`CX_REC` uses indices 0 through h−1. For every h ≥ 1 it asks for one k ≥ 1 such that the sum of the h coded energies at q = hk is at most 4^k. One bounded computation cannot establish the universal condition. `CX_ALL` applies this same condition to every sequence of rows. Equivalently it tests every nonempty finite ordered list, with repetition, since each such list extends to a sequence.

## Sources and proof dependencies

* `Spine/Signal.lean` defines the Dirichlet coefficient formula at degree 3q and cutoff 2^q. It gives a canonical floor code and bounds the energy error using one unit of truncation error and one unit of coding error per coordinate. The floor is a mathematical choice. Efficient certified evaluation for every intended family is separate.
* `Spine/Growth.lean` derives late integer growth for a bad row and the small-energy bound for a regular row from the corresponding hypotheses on exact complex coefficients. `Spine/Cutoff.lean` turns a supplied Cauchy estimate into an expansion with an explicit unit-error threshold.
* `Spine/Packet.lean` forces the order comparison for a single row from the packet. Its converse takes a common cutoff over only the first h rows. It also provides the arbitrary-index variant.
* `Spine/Separation.lean` gives the inverse-radius identity and the algebraic reason why distinct pole locations cannot agree at three distinct shifts. It is an intermediate lemma for the open analytic argument.
* `Spine/CubicLocal.lean` handles the local recurrence for (1−X³)/(1−X)³ and the divisor bound. `Spine/Cubic.lean` gives the multiplicative weights, the fourth-power test with positive part, its exact floor-root version, and its real signed form for every positive epsilon. `Spine/FirstField.lean` connects that arithmetic statement to the first field under explicit Mellin hypotheses.
* `Spine/Plan.lean` uses the abelian laws, the measured finite characters, the field laws, the class-field and Artin deductions, arbitrary unitary Hecke characters, rank induction and strict motivic depth in that order. A motive may instead have a direct comparison. The Euler-node constructor uses a genuine additive order readout.
* `Spine/Readout.lean` separates the forward completed-zero readout from the converse, and states how an independently fixed intended universe maps to the project objects. `main.lean` assembles the implications and equivalences.

## Inputs still owed

1. `CX_ARITHMETIC_CI_RUN` is the mathematical all-parameter prime-error estimate used in the original spine. `CX_REC` is the new arithmetic condition. Neither follows from a recorded run identifier.
2. `Expansion` requires actual untruncated coefficients and a tail estimate. Supply the Euler germ, the exact reference poles, the relation of meromorphic orders to the quotient, and the analytic continuation. The Cauchy constructor still needs its circle bound. `PoleGrowth` requires a principal-part estimate with a unique nearest pole after the moving shift. `RegularGrowth` requires Cauchy bounds for a holomorphic quotient with the necessary exterior and boundary facts. The algebraic separation lemma alone does not give these estimates.
3. `Plan.fieldWitness` and `Plan.unitaryWitness` require the finite-group, class-field and twisted-order arguments for the actual families. A detected abelian constituent must occur in a tower abelian reference with the appropriate persistence of its order. `Plan.standardStep` and `Plan.motiveStep` require actual factorization, descent, or coverage by a tested row. `Covers` compares the assigned orders. Identifying the Euler data with the corresponding functions remains essential.
4. `CubicMellin` is specific to the alternative first-field result and is absent from the general packet endpoint. Its obstruction and regularity estimates are substantial analytic hypotheses. The packet theorem does not require the separate cubic integer condition.
5. The full index must include all number fields, zeta and Dirichlet functions, unitary Hecke functions, finite-image Artin functions, all unitary cuspidal standard functions of positive degree, finite unitary isobaric sums, admitted pure motives and the necessary duals. Fix the motive class independently. Use the genuine completed nontrivial zeros in unitary normalization. The arbitrary family type alone supplies no coverage guarantee. The converse additionally needs every tested finite zero in the right half-strip to give a genuine completed mark.

## Placement

The project-relative folder is `urh-cx-reciprocal` in the same position as the earlier candidate, alongside `The_end_of_rh` and `LeanCutout` in a checkout of `randogelist/attack-on-stokes`. The initial source reference for the prelean draft was main at `3038dd369aadc77de952249f68bc0b729c222e5c`. The Lake paths target the existing GRH and TheEndOfRH packages. The original source attribution and license are retained under `third_party/compact-4330`. Compiled dependencies, generated caches and worker actions are excluded. The intended native target is `+URHCXReciprocal.main:leanArts`.
