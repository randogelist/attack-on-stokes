# Poisson–Lelong Spectral Identity (PLSI)

Frozen endpoint: `POISSON_LELONG_SPECTRAL_IDENTITY`
Classification: conditional theorem harness, prepared source; native work pass not established.
Scope: supporting arithmetic/spectral research; no change to the MMSM project goal or the existing Langlands branch.

## Exact intended mathematical statement

Let F(z) = Ξ(1/2+z) be a nonzero entire centered completion of order at most one with zeros in a bounded vertical strip. Write a zero as α+iγ with multiplicity d. On the (b,t) plane define

    Z = Σ_(α,γ) d δ_(α,γ)
    ν_b = Σ_(α≤b) d P_(b−α)(t−γ)
    P_h(dt) = (1/π) h/(h²+t²) dt  (h>0),  P_0 = δ_0.

Then, as distributions,

    (∂_b + sqrt(−Δ_t)) ν = (1/(2π)) Δ_(b,t) log|F| = Z.

The zero-divisor identity is Poincaré–Lelong in one complex variable; the
evolution identity is the forced Cauchy–Poisson semigroup equation.
Assume the analytic integrability and local-finiteness needed for the
distributional pairings and the exact reflection F(−conj z)=0 when F(z)=0.
The weak test jets must represent genuine smooth compactly supported tests,
their b-derivatives, |D_t| action, and plane Laplacians. At zeros the assigned
value of log|F| does not affect its locally integrable distribution.

## What this Lean source establishes, conditional on its inputs

* PLSI by composing the two weak source-pairing theorems.
* Right-source nullity iff no positive-real-part centered zero, by measure
  monotonicity, positive zero atoms and the zero-divisor support.
* Source-free evolution on b>0 iff critical-line confinement, using
  test separation and reflection.
* Universal family equivalence.
* Exact primitive Dirichlet GRH equivalence for supplied Dirichlet
  normalization adapters, using Mathlib's actual DirichletCharacter.LFunction,
  not a proposition variable named GRH.

No new axiom or sorry is declared. AnalyticProviders explicitly assumes the
Duhamel source identity, the Poincaré–Lelong identity, all displayed
integrability, zero-divisor support and multiplicity, reflection and
test separation. These are not proved or implemented by this lightweight
receiving harness. The actual Poisson sum, exact analytic order and test-jet
identifications are part of the future analytic provider, not manufactured
by this module. The normalization adapters also remain explicit inputs.
The harness does not construct an inhabitant of SpectralConservation.
PLSI alone is compatible with off-critical zeros.

## Native target

    repository: randogelist/attack-on-stokes
    branch: main
    package: endpoints/poisson-lelong
    target: +PoissonLelong:leanArts
    toolchain: leanprover/lean4:v4.33.0
    mathlib: db584cd6d46c92f209a44c0f1c829460d327499d

The foundation is copied from the Langlands assembly (its exact dependency
lock is retained, changing only the package name). No remote topic branch
or existing package is modified. No local Lean, Lake, kernel audit or
explicit hashing is performed. A native work check requires a fresh
immutable request in private randogelist/test/main with an explicitly
assigned native E worker. Publication of source alone is not submission,
a work pass, final certification, database admission or binary publication.
