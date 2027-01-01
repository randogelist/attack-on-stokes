# Frontier 14 · shared prefix assembly

The opt-in Lake target is `+CollatzDeltaOne.PrimeTransfer.Frontier14.main:leanArts` in `Local_bin/CollatzDeltaOne`. This source is prepared for a native work check. The [entry theorem](main.lean) keeps the existing unconditional lower bound and both new conditional implications on one ordinary density.

## Reused results

[Prices.Bounds](../Prices/Bounds.lean) was [checked on Leaner‑02](https://github.com/randogelist/test/actions/runs/53103715146/job/164442210752) at [01835d4](https://github.com/randogelist/attack-on-stokes/commit/01835d4ce893807f0c3624b101b160a1c5f1c868). Its exact request named that target. The historical result covers the old source only.

| Existing result | Use here |
|---|---|
| `Prices.narrow_bounds` and [`NarrowBound.natural_density`](../Prices/NarrowDensity.lean) | The same inclusive limit, exact bound, unconditional decimal, interval conversion and earlier conditional sample result. |
| [`Inverse.affine_le`](../../Spine/Inverse.lean), [`odds_cut` and `factor_cut`](../../Spine/Cut.lean) | Read the reverse prefix in the project's odd-step convention and cut a combined return at the suffix. |
| [`SourceProof`](../Prices/SourceProof.lean) | Accelerated terminal clocks, sample sizes and the first 746 steps of the sample descent. |
| [`Prices.layers`](../Prices/Layers.lean), [`starts_le_window`](../Prices/Starts.lean), [`of_window`](../Prices/Harmonic.lean) | Convex price estimate, harmonic comparison for odd starts and passage to the density limit. |
| [`Prices.Intervals`](../Prices/IntervalTransfer.lean) | The original fast-start set, both deadlines, normalized count and limiting identity. |

The old assembly has a fixed 17,416-step suffix and the old visit transfer uses 0.13196807048. [Assembly](Assembly.lean) handles both new lengths with one proof of label recovery, separation, heights and reciprocal mass. [Pieces](Pieces.lean) supplies the common disjoint-union argument for starts.

## What remains conditional

The [selector](PrefixMax.lean) maximizes the exact sum of $3^k/2^n$ over prefix-free subsets of a **supplied finite pool**. The [length screen](PrefixDepth.lean) allows 342 lengths per mark count for the eventual route and 347 for the timed route. The [prediction test](PrefixPredict.lean) still checks the orbit. A feasible subfamily suffices for a lower estimate through `Pool.lower` and `Plan.lower`. The nominal optimum is a specification, with no requirement to reduce an entire tree during elaboration.

Both plans need a high odd source band, later descent, an exceptional set, candidates and actual 531-mark suffixes for the allowed stops. A plan alone implies no positive lower bound on its value.

* [Eventual](Eventual.lean) uses budget 287 and length 16,961. Success of the sources, a lower price estimate and local visit sets remain inputs. `Ordinary.of_bids` accepts the source yield and per-source funding. Under these inputs the target is $\delta_1>1.2137081072\,2^{-36359}$.
* [Timed](Timed.lean) uses budget 292 and length 18,439. The source credit and individual fast-start payments remain inputs. They imply $\delta_1\ge 3\cdot1.5605473023\,2^{-37717}$ using large cutoffs alone. The extra `Timed.Bridge` covers the short range for the count at every $N\ge4$.

The unconditional density estimate remains the one from the checked endpoint. There is no assumption of a new source certificate, prime agreement or universal termination in that estimate.
