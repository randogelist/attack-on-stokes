# GP_AHVRPNT — four-dimensional prime moments

Prepared Lean source for the AHVRPNT compile packet, 20 December 2026. The initial revision received static inspection. Native evidence belongs to the exact source revision and worker request.

## Main identity

For `Re s > 1` put \(M_k(s)=\sum_{n\ge2}\Lambda(n)(\log n)^k n^{-s}\). The principal source statements are `GP_4D_PRINCIPAL_MOMENT` and `GP_4D_ZETA_MOMENT` in the namespace `AHVR.PrimeReconstruction.GP4D`.

\[
 M_k(s)=\frac{(-1)^k}{(k+1)!}
  \left.\Delta_4^k\left[-\frac{\zeta'}{\zeta}\left(s+\frac{\sum_i y_i^2}{4}\right)\right]\right|_{y=0}.
\]

The Cartesian variable has type `Fin 4 → ℝ`. Each summand of the Laplacian is an ordinary second derivative along a real coordinate line with complex output. The signed power is written as \((-1)^k\Delta_4^k\). The proof also covers character twists before specializing to level one.

If \(z=s+|y|^2/4\), the second derivative along axis \(i\) equals \(y_i^2 f''(z)/4+f'(z)/2\). Summing gives \(R_s f(z)=(z-s)f''(z)+2f'(z)\). Equality along every nearby axis permits iteration. Differentiating the radial expression \(n\) times and setting \(z=s\) gives \((R_s f)^{(n)}(s)=(n+2)f^{(n+1)}(s)\). Thus \(R_s^k f(s)=(k+1)!f^{(k)}(s)\). The signed moment follows from differentiating the absolutely convergent twisted von Mangoldt series. The first three unsigned multipliers are 1, 2 and 6.

## Integration

| Item | Value |
|---|---|
| Prelean reference snapshot | `randogelist/attack-on-stokes` main at `0f87dd795584f4b6c6a4f8da4f8c6e4345945001` |
| Package | `LeanCutout/CompilePackets/AHVRPNT` |
| Source root | `LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/GP4D/main.lean` |
| Scoped target | `+AHVRPNTChecks.GP4D.main:leanArts` |
| Toolchain | `leanprover/lean4:v4.33.0` |
| mathlib revision | `db584cd6d46c92f209a44c0f1c829460d327499d` |

The existing packet supplies `AHVRPrimeMoments` and its imports. This module leaves the existing aggregate, release selectors, toolchain and package configuration unchanged. The new root is separately addressable.

| Source in GP4D | Main content |
|---|---|
| Spine/Radial.lean | Profile operator, derivative recurrence and factorial at the center |
| Spine/Cartesian.lean | Four real axes, reduction, equality of local derivatives and iteration |
| Spine/Moments.lean | L-series differentiation, ζ identification, A24/A25 and convergence of cutoffs |
| Spine/Euler.lean | Corrected cutoff limit and A26 from local Gamma analyticity |
| Spine/Taylor.lean | Exact coefficient identities, A27 transport and Taylor convergence on disks |
| Spine/Boundary.lean | Transport of the A21 limit to the GP and A28 responses |
| main.lean | Principal identities and the equivalence of A21 with the principal conjunction |

## Dependency boundary

The Euler-germ calculation uses `primeIntegral_tendsto` for the pole term and differentiates the equality of germs given by the prime cutoff limit. Its source does not invoke the historical A26 proof, a primitive-character premise, or a zero-free continuation. The existing definitions and A24–A25 come from a package that also contains stronger theorems. A source comparison cannot establish kernel dependencies.

`hasSum_gp_euler` gives the actual sum \(C_\chi-M_{0,\chi}\) at the chart point for \(1/2<a<5/2\). The larger range \(0<a<3\) in `hasSum_gp_of_continuation` uses an explicit differentiable continuation \(D\) with the Euler normalization. Its sum is \(D(\mathrm{chart}(a,t))\). The literal character-response HasSum predicates are equivalent by `GP_4D_A27_IFF`, which alone provides no convergence.

`GP_4D_A21_IFF_A21_AND_A28` reduces the principal conjunction to A21. The forward proof takes the continuation and the weak boundary statistic from A21. It sums first, then uses equality of the response functions for every sufficiently large cutoff. The reverse implication is projection. No implication from A28 alone is asserted.

The separate finite-prime heat inequality in equation (6) of GP_AHVRPNT_Link.md, its implication to A21, and an independent global witness remain outside this source. The \((k+1)!\) here is the radial normalization. The Taylor coefficient uses \(k!\), and the finite Laguerre pairing has its own scale.
