# All-dimensional Emporer

The [B-Tier derivation](ANALYTICAL_EMPORER_ALL_DIMENSIONS_B-TIER.txt) extends
[PR01](../PR01/PriorityBase/PR01.lean) to every finite product
**𝕋ᵃ × ℝᵇ**, with d = a+b ≥ 1. The periodic case uses d primes. The mixed
case uses d+b primes to index each frequency cell and its internal Fourier
series. On ℝᵈ the central cell carries genuine low-frequency data.

**PreLean r2.** The seven modules below are source drafts. No Lean compilation
or verification result accompanies this revision. The paper has no open WX
endpoints. Every BX still requires native checking and the mathematical
pieces in the last column still require implementation.

[Prefix](EmporerAllDimensions/Spine/Prefix.lean) · [Source order](ANALYTICAL_EMPORER_ALL_DIMENSIONS_PRELEAN_PREFIX.txt)
· [Root](EmporerAllDimensions/main.lean) · [Shared definitions](EmporerAllDimensions/Spine/Core.lean)
· [Periodic source](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D2_TORUS.lean)
· [Euclidean source](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/EuclideanSobolev.lean)

## Source map

| Paper | Proof drafts in this revision | Remaining Lean work |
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
mixed-domain theorem. Both are uncompiled.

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
