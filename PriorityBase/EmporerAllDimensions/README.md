# All-dimensional Emporer

The [B-Tier derivation](ANALYTICAL_EMPORER_ALL_DIMENSIONS_B-TIER.txt) extends
[PR01](../PR01/PriorityBase/PR01.lean) to every finite product
**𝕋ᵃ × ℝᵇ**, with d = a+b ≥ 1. The periodic case uses d primes. The mixed
case uses d+b primes to index each frequency cell and its internal Fourier
series. On ℝᵈ the central cell carries genuine low-frequency data.

**Native checks.** At [revision c6f7d34](https://github.com/randogelist/attack-on-stokes/commit/c6f7d3402bffc0ab9ffbd15022a6a1a0d497463f),
Leaner 03 completed the BX01–BX07 prefix and the downstream root in separate
builds with exit code 0. The root defines the all-dimensional statement as a
proposition. The seven source modules cover parts of the paper.
[MixedPrefix r4](https://github.com/randogelist/attack-on-stokes/commit/269579d490547fca4007fe6718c34492fbe0d741)
also completed on [Leaner 03](https://github.com/randogelist/test/actions/runs/51955420793/job/160636629809)
with exit code 0. The downstream
[DomainPrefix r3](https://github.com/randogelist/attack-on-stokes/commit/e1c86d9bcc0cc88a1638a900839ada0c8a0e8acb)
completed [its separate native build](https://github.com/randogelist/test/actions/runs/51961243969/job/160654861427)
with exit code 0.

[Domain prefix](EmporerAllDimensions/Spine/DomainPrefix.lean) · [Mixed prefix](EmporerAllDimensions/Spine/MixedPrefix.lean) · [Periodic prefix](EmporerAllDimensions/Spine/Prefix.lean) · [Original source order](ANALYTICAL_EMPORER_ALL_DIMENSIONS_PRELEAN_PREFIX.txt)
· [Root](EmporerAllDimensions/main.lean) · [Shared definitions](EmporerAllDimensions/Spine/Core.lean)
· [Periodic source](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D2_TORUS.lean)
· [Euclidean source](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/EuclideanSobolev.lean)

## Source map

| Paper | Scope of the r7 sources | Work beyond r7 |
|---|---|---|
| [BX01](EmporerAllDimensions/Spine/BX01.lean) | Invertible prime address, half-open cell equivalence, integer sinc sampling, periodic wave | Measure transport, the cell basis, mixed Plancherel, identification of the coordinate matrices and the weighted inverse |
| [BX02](EmporerAllDimensions/Spine/BX02.lean) | Finite and infinite weighted bounds, exact scalar extremizers, discrete optimal constant criterion, sufficient lattice and Euclidean losses | Solenoidal sharpness at and below the threshold, mixed absolute derivative tails, completeness and topology |
| [BX03](EmporerAllDimensions/Spine/BX03.lean) | Cube analysis, unique raw range, prime synthesis, Euclidean moments, filter convergence, native periodic energy and the [periodic array range](EmporerAllDimensions/Spine/PeriodicRange.lean) | Identify the lifted physical core and compare the Sobolev and jet topologies, including completeness and local convexity |
| [BX04](EmporerAllDimensions/Spine/BX04.lean) | Unique carries, closed kernel formulas, tensor mass identity and periodic physical multiplication | Evaluate the triangle integrals, prove the mixed physical product and weighted convergence |
| [BX05](EmporerAllDimensions/Spine/BX05.lean) | Projector algebra and pointwise iteration limit, array transport, periodic mean cancellation and signed physical evolution | Conjugate the projection through the cell basis, prove strong convergence and two-way mixed evolution with pressure |
| [BX06](EmporerAllDimensions/Spine/BX06.lean) | Zero padding and projection, native solenoidal Euclidean homeomorphism, Schwartz criterion and angular energy | Complete the field-level lifts, face-jet gluing and exact compatibility with the discrete mixed transform |
| [BX07](EmporerAllDimensions/Spine/BX07.lean) | Analytic continuation of a finite cell, vanishing of the raw Euclidean coefficients, skew cancellation and cutoff recovery | Derive the cell hypothesis from (R3), prove multiplier continuity and rational skew approximation in every level |

## Prefix

The narrower entry point `EmporerAllDimensions.Spine.PeriodicRange` imports
BX01–BX03. It compares all square levels with all absolute moments, using
q = ⌊d/2⌋ + 1 in the forward estimate. It then transports the four array
conditions to BX03 and reindexes synthesis by the original pair of lattices.

`EmporerAllDimensions.Spine.Prefix` adds BX04–BX07. Its theorem
`Prefix.periodic_range` expresses both analysis and reconstruction for a
unique field on the torus. The root imports the prefix and applies uniqueness
of unordered sums in `periodic_representative`. Neither entry point proves the
mixed-domain theorem.

## Mixed-domain prefix

The entry point is [MixedPrefix.lean](EmporerAllDimensions/Spine/MixedPrefix.lean).
It imports the compiled root through MixedSynthesis. The root and the r7
prefix have no dependency on these modules. The separate Lake target is
`+EmporerAllDimensions.Spine.MixedPrefix:leanArts`.

| Source | Statement in r4 |
|---|---|
| [MixedMeasure](EmporerAllDimensions/Spine/MixedMeasure.lean) | The half-open translates partition the Euclidean factor. The mixed index equivalence preserves counting × Lebesgue measure in both directions. |
| [MixedParseval](EmporerAllDimensions/Spine/MixedParseval.lean) | For (2), a cell coefficient at n equals a torus Fourier coefficient at −n. The L² expansion gives Parseval, uniqueness up to null sets and surjectivity onto square-summable sequences. |
| [MixedCells](EmporerAllDimensions/Spine/MixedCells.lean) | Both bounds in (4), with constant 1 + π√b and the corresponding powers at each level. |
| [MixedEnergy](EmporerAllDimensions/Spine/MixedEnergy.lean) | Equivalent spectral and array energies at each order, a scalar filter comparison, and the weighted cell range for (R1). |
| [MixedPackets](EmporerAllDimensions/Spine/MixedPackets.lean) | The negative plane wave has the stated sinc coefficients. Parseval gives the exact residual sum of squared wave amplitudes, the order-zero case of (6). |
| [MixedReality](EmporerAllDimensions/Spine/MixedReality.lean) | Reflection negates the cell index while retaining the inner index. The analysis is Hermitian and the sum of a convergent Hermitian expansion is real and periodic. |
| [MixedSynthesis](EmporerAllDimensions/Spine/MixedSynthesis.lean) | The order-zero estimate in (7) for 2q > a+b, uniform absolute tails, and a unique pointwise real periodic lift from (R1) and (R2). |
| [MixedPrefix](EmporerAllDimensions/Spine/MixedPrefix.lean) | `realizations` combines the two inverses. `range_of_physical_comparison` lists the remaining forward and inverse hypotheses for `MixedRange`. |

The spectral inverse supplies cell functions. The pointwise inverse supplies
a real lift. Identifying them through the physical Fourier transform still
requires mixed Plancherel, integrability of the strip coefficients and the
inverse formula. The derivative estimates, identification of X with the
frequency multiplier in (3), divergence, smoothness and comparison with
physical jets in `MixedTopology` remain open. The product, evolution,
dimension and density work in BX04–BX07 is tracked above.

## DomainPrefix

The target `+EmporerAllDimensions.Spine.DomainPrefix:leanArts` imports
MixedPrefix. Its r3 build covers the following results.

* **Periodic coordinates (I01).** PeriodicSplit eliminates one component
  at each nonzero frequency by the divergence equation. SlotIndex and
  RealSlots encode the remaining Hermitian pairs by real rapid sequences,
  controlling the weights in both directions. In
  [DomainReduction](EmporerAllDimensions/Spine/DomainReduction.lean),
  `torusChange` composes these maps for any two dimensions at least two.
* **Euclidean reduction (I02).** For each d ≥ 2, `domain_iff_euclidean`
  reduces the original Fréchet isomorphism to the Euclidean sequence
  bridge. SchwartzCurl, [SchwartzSplit](EmporerAllDimensions/Spine/SchwartzSplit.lean)
  and RapidProduct give an inductive route. The two remaining inputs to
  `domain_of_scalar` are scalar Schwartz slicing with a continuous primitive
  (`Slice`) and scalar Schwartz coordinates (`ScalarRapid`). The Euclidean
  space here consists of solenoidal Schwartz fields.
* **Mixed recovery.** [MixedTrace](EmporerAllDimensions/Spine/MixedTrace.lean)
  interpolates square-summable real samples in the central cell.
  [DomainPrefix](EmporerAllDimensions/Spine/DomainPrefix.lean) places the
  periodic coordinates on an integer ray in one periodic component for
  a,b ≥ 1. The theorem `torus_to_mixed` gives an injective realization with
  exact sample recovery. Surjectivity onto all mixed fields, membership in
  the physical core and transport of the PDE are outside this conclusion.

## Scalar Schwartz inputs

The [paper derivation](SLICE_SCALAR_RAPID_B-TIER.txt) gives the two
constructions and the precise boundary of the new Lean work.

| Native target | Leaner 03 check | Scope |
|---|---|---|
| [Slice](EmporerAllDimensions/Spine/Slice.lean) | [r2 passed](https://github.com/randogelist/test/actions/runs/51965018875/job/160666739180) at [1e54fb0](https://github.com/randogelist/attack-on-stokes/commit/1e54fb0be8f35184a3e8ac048b601ca3b99db4fa) | `slice_exists` constructs the slice in every dimension. `solenoidal_split` gives the continuous linear field decomposition. |
| [ScalarRapid](EmporerAllDimensions/Spine/ScalarRapid.lean) | [r4 passed](https://github.com/randogelist/test/actions/runs/51966115334/job/160670211586) at [7dabc56](https://github.com/randogelist/attack-on-stokes/commit/7dabc5682057e564765e0a1b6c7d117aa9170a32) | Sampling has a continuous linear section. The converse retraction is equivalent to `ScalarRapid d` for positive d. |

## From Euclidean fields to the two-torus

[TorusTwo](EmporerAllDimensions/Spine/TorusTwo.lean) imports both modules.
Leaner 03 completed [r1](https://github.com/randogelist/test/actions/runs/51967030901/job/160673151253)
at [0c0994d](https://github.com/randogelist/attack-on-stokes/commit/0c0994d09216c84e934a5ead7e57cf1eafe549f6)
with exit code 0 for `+EmporerAllDimensions.Spine.TorusTwo:leanArts`.
Lean reported only `propext`, `Classical.choice` and `Quot.sound` for
`split_surjection`, `iso_iff_scalar` and `intertwines_iff`.

For d ≥ 2 the input consists of real divergence-free Schwartz fields on ℝᵈ.
The output consists of smooth mean-zero divergence-free fields on 𝕋² with
the uniform jet topology. The declarations belong to
`EmporerAllDimensions.TorusTwo`.

| Declaration | Statement |
|---|---|
| `periodic` | Continuous linear equivalence of periodic data on 𝕋ᵈ and 𝕋². |
| `split_surjection` | The continuous linear maps P = `toTorus` and J = `fromTorus` satisfy P(J(v)) = v for every torus datum. P is onto and J is injective. |
| `nonzero_kernel` | Some nonzero Euclidean field projects to zero. This particular P cannot have a two-sided inverse. |
| `iso_iff_scalar`, `iso_iff_retract` | Existence of a full continuous linear equivalence is equivalent to `ScalarRapid d`, or equivalently to `ScalarBridge.Retract d`. |
| `intertwines_iff` | For given evolution maps, projected outputs must agree on each input fibre and agree with the specified torus evolution on lifted data. Together these conditions suffice. |

P reads one scalar potential in the solenoidal splitting and samples it
at the positive integer points of the first axis. Torus synthesis uses the
resulting rapid sequence. J reverses these steps by bump interpolation and
field assembly. A scalar bump supported within distance 1/2 of the origin
has value one at zero but vanishes at every sampling point. Its assembled
field witnesses the nonzero kernel.

The local chart, coefficients, atoms and bounds in
[WindowFourier.Data](EmporerAllDimensions/Spine/WindowFourier.lean) would
supply the scalar hypothesis via `iso_of_windows`. Their construction and
the two evolution conditions for Navier–Stokes remain separate obligations.

## Assembly

The Lean namespace is `EmporerAllDimensions`. The pointwise value of the
i-th component of A[k,n] is written `A i k n`. The package keeps the
historical spelling of the theorem and reuses the native `Emperor` convention.

The root defines `ANALYTICAL_EMPORER_ALL_DIMENSIONS` as a **proposition**
for the representation and topology clauses. It is an open target. The
root theorem `mixedRange_of_inverse` reduces the uniqueness requirement to
a forward transform with synthesis and a right inverse. The product, evolution
and approximation results are tracked separately in the table. The periodic
projection and mixed product definitions alone do not supply a mixed PDE proof.
There is no assertion of global regularity or full-measure coverage.

For native work, use the package directory `PriorityBase/EmporerAllDimensions`
inside a complete checkout. The root module is `EmporerAllDimensions.main`.
The [Lake configuration](lakefile.toml) uses Lean 4.33.0 and the repository's
`NativeMathlib433` plus selected project sources. It adds no network dependency.
The new library is isolated from the existing PR01 and D2 build targets.
