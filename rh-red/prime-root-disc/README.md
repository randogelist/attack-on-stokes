# RH-RED prime-root disc comparison

This package prepares four single-theorem measurements. The candidate is
`RHRedPrimeRootDisc.Compare.discRH`. The control and the earlier prime-root
package remain unchanged. The native work target is
`+RHRedPrimeRootDisc:leanArts` with Lean 4.33.0.

## What changes in the proof

For every fixed positive multiple M of 4 and natural A, the window theorem
uses a single cutoff in W for all k > 1, M^k ≤ W^A and U ≥ W. It seeks a
prime root p congruent to 1 modulo M^k with U < log p ≤ U + W. It makes
no fixed-width claim. Only the earlier comparison B uses that stronger result.

* `Series` applies the compact proof's small-disc estimate at radius
  1/√W and sums the logarithmic derivatives over the characters.
* `Partial`, `Pieces`, `RealBounds` and `Boundary` cut the Dirichlet series
  at exp(U + W/2) and bound each semicircle separately.
* `Multiplier`, `Budget` and `Peak` use the maximum modulus principle.
  For q = M^k ≤ W^B the multiplier has order 2B + 2 at the imaginary
  endpoints. If every initial segment had weighted mass at most 2y/5,
  the boundary norm would be bounded by 33/35 + 1/32 < 1, while the
  centre value is 1. Thus some y in (exp U, exp(U + W)] has
  φ(q) times the von Mangoldt sum over the segment in class 1 exceeding 2y/5.
* `Exclusion` charges at most y/35 for higher powers and 64y/175 for
  primes with a predecessor when 210 divides q. Their sum is 69y/175,
  below 70y/175. `Window` uses base 210M and exponent 5A when needed,
  and projects the congruence back to M^k. The ordinary control takes
  the original base and removes only higher powers.
* `Data` keeps the two data constructions identical apart from the
  window theorem. This duplicates some source to preserve the shape of
  the earlier input. Each measured root reaches only its own provider.

## Comparison

| Tag | Exact theorem selector | Arithmetic input |
| --- | --- | --- |
| A | `RHRed.RadialCheck.radialRH` | Existing compressed radial proof |
| B | `RHRedPrimeRootDisc.Compare.fixedWidthRH` | Existing fixed-width prime-root argument |
| C | `RHRedPrimeRootDisc.Compare.discRH` | Growing prime-root window from the disc |
| D | `RHRedPrimeRootDisc.Compare.ordinaryRH` | Ordinary prime window from the same disc |

`Compare` starts with the radial arithmetic proof before folding, replaces
the data input and its uses, then replays the fold with the same 350,000
node limit. It includes the new modules in the eligible set, protects
the data boundary and keeps `RHRed.LargeDescent.criterion` fixed.
It checks each selected supplier, the closed RH type, the final application,
the absence of another closed RH input and the three standard axioms.
It reports reachable compound nodes. These counts do not determine ERC.

## Exact measurement on a native Leaner

The separate `measure-erc.sh` follows the single-theorem convention in
[LEANEXPORT_ERC.txt](https://github.com/randogelist/workflows-paradise/blob/d6e45427d42404ef1dc0b6e3962c917522965e30/LEANEXPORT_ERC.txt).
Lake and the build request do not launch it. Its inputs are a verified
native build with the package library first in LEAN_PATH followed by
its compatible dependency libraries, and RHRED_COMMIT set to the source
revision for that build. The revision is supplied by the caller.
It uses the same installed leanexport-4.33.0 and the same compiled
`RHRedPrimeRootDisc.Compare` module for all four independent exports.
The reader checks the Lean and format versions, terminal theorem record,
type and proof references and axiom names. Streams, counts and diagnostics
stay in a fresh native directory. Any failure stops the comparison.
Negative C−A means fewer records than the compressed control. C−B measures
the change from the earlier root argument. C−D includes the modulus
enlargement and the predecessor exclusion. Only a complete native run
can establish the sign of these differences.

## Provenance

The character and data arguments adapt the compact GRH sources of
Levent Alpöge with Claude, copyright 2026 Anthropic, PBC. See LICENSE and
NOTICE. The folding code follows RHRed/RadialCheck.lean, with the original
project sources at d2d9a368. The predecessor argument reuses the prime-root
package. Both root variants split the primes at y^(15/16) following the
Counting module at 337e7d7f. C applies the sharper totient bound for
multiples of 210. The interval estimates reuse the weak PNT package definitions.
This experiment records no certification or export result.
