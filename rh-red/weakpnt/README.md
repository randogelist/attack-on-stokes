# Uniform WeakPNT_AP for RH-RED

**Source candidate · 20 December 2026 · Lean 4.33.0**

The package lives at `rh-red/weakpnt` and uses the parent RHRed package and the sibling KTheta6N package through relative Lake paths. It preserves the upstream default targets and dependency locks.

**Native build history.** E-07 reported errors in `abel_hasSum` and `sum_piece` at [b5794acb6306](https://github.com/randogelist/attack-on-stokes/commit/b5794acb630601458333ab69b9d1e6a7ff8c3984). At [9e53cc7d1199](https://github.com/randogelist/attack-on-stokes/commit/9e53cc7d1199d0fcd26d3585dfeab3fdcebd71e1) it built both corrected modules and `RHRedWeakPNT.Spine.Uniform`. The package build exited with code 1 when `Data` imported two definitions named `nabla`. Verification of the corrected package root remains pending.

**Import compatibility.** The [Wiener forward difference](../../KTHETA_6N_ZETA5/KTheta6N/Spine/PNTA_Wiener.lean) now has the full name `KTheta6N.Wiener.nabla`. Its exported alias preserves the short spelling for PNT proofs. The compact library keeps its separate `nabla` for the Schur module. Code using both libraries can refer to the forward difference by its full name.

## What changes in RH-RED

The original data construction needs a prime congruent to 1 modulo a growing power of a fixed integer. The new proof uses `RHRedWeakPNT.prime_window` at the call in [data_of_uniform](RHRedWeakPNT/Spine/Data.lean). The modulus base there is `P.N₀ * P.d`. The [direct radial proof](RHRedWeakPNT/Spine/Radial.lean) consumes that new data witness. The new [endpoint](RHRedWeakPNT/main.lean) uses `RHInterchange.fromFixedBound`.

The direct orbit estimate still uses `RHNative.CompactPrimeError.star_inequality`, `RHRed.coarseWindow` and `RHRed.RadialOrbit.remainder_eq`. Uniform weak PNT supplies auxiliary primes only. It does not establish the RH-scale error on its own. The original constructor and prime supplier are present upstream in imports. Neither is called as a supplier by the new source. Reachability in the elaborated proof would require a separate native check.

## Mathematical interface

Fix a positive integer $M$ with $4\mid M$, a natural exponent $A$ and $\varepsilon>0$. For all sufficiently large real $x$, **simultaneously** for every $k\ge 2$ with $q=M^k\le (\log x)^A$ and every $0\le a<q$ with $\gcd(a,M)=1$, the target bounds are

$$
 |\varphi(q)\psi(x;q,a)-x|\le\varepsilon x,
 \qquad |\varphi(q)\vartheta(x;q,a)-x|\le\varepsilon x.
$$

Both sums include the upper endpoint. The cutoff may depend on $M,A,\varepsilon$. The proof uses $Q=M^2$ even when $8\mid M$. This choice covers all bases allowed by the general RH-RED input, including $M=4$.

The stronger intermediate window gives $p\equiv1\pmod q$ and $U<\log p\le U+\log 2$ whenever $W$ is sufficiently large, $q\le W^A$ and $U\ge W$. The compatibility theorem restores the original upper restriction $U\le W^A$ and the original closed window.

## Implementation map

All local names below belong to `RHRedWeakPNT`.

| Source | Intended role |
|---|---|
| [Defs](RHRedWeakPNT/Spine/Defs.lean), [Fixed](RHRedWeakPNT/Spine/Fixed.lean) | Use the existing `WeakPNT_AP` at fixed modulus. Convert the strict natural cutoff to the inclusive real cutoff. Take a common cutoff over finitely many reduced residues. |
| [Projection](RHRedWeakPNT/Spine/Projection.lean) | Prove that characters of order dividing two factor through $M^2$. Subtract the entire image of change of level by exact orthogonality. |
| [Abel](RHRedWeakPNT/Spine/Abel.lean), [Continuation](RHRedWeakPNT/Spine/Continuation.lean) | Sum each complete period to zero. Retain the finite boundary term and extend the Abel series to $\Re s>1/2$ by normal convergence and analytic uniqueness. |
| [StripBound](RHRedWeakPNT/Spine/StripBound.lean), [Strip](RHRedWeakPNT/Spine/Strip.lean) | Bound the initial sum by the harmonic sum and the tail by the $5/4$ zeta series. Select a common thin strip for every relevant character and height. |
| [Principal](RHRedWeakPNT/Spine/Principal.lean), [Disc](RHRedWeakPNT/Spine/Disc.lean), [Jet](RHRedWeakPNT/Spine/Jet.lean) | Apply the Euler product inequality for exponents $3,4,1$. Transfer its lower bound to small discs, then estimate derivatives of $-L'/(sL)$ by Cauchy. |
| [Phase](RHRedWeakPNT/Spine/Phase.lean), [Parts](RHRedWeakPNT/Spine/Parts.lean), [Budget](RHRedWeakPNT/Spine/Budget.lean) | Differentiate the oscillatory factor, retain both endpoints at every integration by parts and absorb the resulting scalar bound. |
| [Perron](RHRedWeakPNT/Spine/Perron.lean), [Saving](RHRedWeakPNT/Spine/Saving.lean) | Apply `GlobalTheory.PerronPsi.truncated_perron_psi`. Both `PerronSaving` and `TwistedSaving` have proof bodies in Saving. |
| [Uniform](RHRedWeakPNT/Spine/Uniform.lean), [Window](RHRedWeakPNT/Spine/Window.lean) | Deduct the character count, combine with the fixed theorem, remove higher powers, and subtract the two dyadic prime sums. |

### Analytic choices

Write $L=\log x$, $T=L^{D+4}$ and $J=2(D+4)$. On the line $1+1/L+it$ the phase has norm $e x$ and frequency of norm $L$. Choose $R=C\log L$ with $C$ depending on $A,D,J$. Eventually $R^{18+16J}\le L$. An auxiliary strip of width $4/R$ controls nonprincipal $L$-functions at all required heights. It extends slightly left of one. The Perron contour stays to the right of one throughout.

For $\chi^2\ne1$, the product bound at $1+R^{-16}+it$ gives $|L(s,\chi)|\ge R^{-13}$ there. Moving by at most $2R^{-16}$ costs at most $2R^{-14}$ since the first derivative is bounded by $R^2$. This gives the reciprocal bound $R^{14}$ on the small discs. Cauchy bounds the first $J$ amplitude derivatives by $L$ on the segment and by $L/T$ at its ends. The extra integrations allow the final integral to be bounded using its full length $2T$.

The resulting estimate on the twisted sum is $x/L^D$ eventually. Taking $D=A+B$ leaves a difference of at most $x/L^B$ between the normalized sums at $M^k$ and $M^2$. This is a rate for the **difference** only. The base theorem remains qualitative.

## Verification targets

| Native target | What the source asks Lean to check |
|---|---|
| `+RHRedWeakPNT.Spine.Saving:leanArts` | Uniform cancellation for characters with nonprincipal square, independently of the KTheta6N fixed theorem |
| `+RHRedWeakPNT.Spine.Uniform:leanArts` | Growing-modulus theorems and windows without importing the RH-RED arithmetic route |
| `+RHRedWeakPNT:leanArts` | Package root including the [six interface examples](RHRedWeakPNT/Checks.lean), data construction, fixed prime bound and endpoint |

The package source was checked for import cycles, missing local modules, disconnected files, placeholder proofs, new axioms and unexpected calls to the old suppliers. The prime-window statement was compared with the pinned Powers statement. The data and radial proof bodies were compared with the pinned originals after the intended names and call sites were substituted. These checks do not test Lean elaboration, tactic success, resource limits or the joint import environment.

## Source and attribution

* [KTheta6N PNTA_Wiener](https://github.com/randogelist/attack-on-stokes/blob/6c6d8ec153bbb5c8511beec9ba76bb5992c16254/KTHETA_6N_ZETA5/KTheta6N/Spine/PNTA_Wiener.lean#L3669) and [PNTA_Consequences](https://github.com/randogelist/attack-on-stokes/blob/6c6d8ec153bbb5c8511beec9ba76bb5992c16254/KTHETA_6N_ZETA5/KTheta6N/Spine/PNTA_Consequences.lean#L2261) derive from contributors to [PrimeNumberTheoremAnd](https://github.com/mo271/PrimeNumberTheoremAnd/tree/04d81b2a68ea3548b9990813fdc463c78511f412), Apache 2.0. Fixed adapts the cutoff conversion.
* [Truncated Perron](https://github.com/randogelist/attack-on-stokes/blob/6c6d8ec153bbb5c8511beec9ba76bb5992c16254/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TruncatedPerronPsi.lean#L436) is imported from AHVRPNT through the existing dependency graph.
* [AuxiliaryPrimes](https://github.com/randogelist/attack-on-stokes/blob/6c6d8ec153bbb5c8511beec9ba76bb5992c16254/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Lib/Analytic/Primes/AuxiliaryPrimes.lean#L42), [DataExist](https://github.com/randogelist/attack-on-stokes/blob/6c6d8ec153bbb5c8511beec9ba76bb5992c16254/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Data/DataExist.lean#L47) and [RadialOrbitDirect](https://github.com/randogelist/attack-on-stokes/blob/6c6d8ec153bbb5c8511beec9ba76bb5992c16254/rh-red/RHRed/RadialOrbitDirect.lean) supply the adapted proof fragments. See the accompanying [LICENSE](LICENSE) and [NOTICE](NOTICE) for the compact edition and the changes identified in the file headers.
