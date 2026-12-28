# Two extensions of the external endpoint packets

| Previous endpoint | New declaration | Verification |
| --- | --- | --- |
| The q = 3 square-loop formula rounds to the certified table for dimensions 3 through 11 | `DimensionDomainBatch.ising_square_loop_high_dimension` | Unconditional limit along all natural dimensions |
| The zeta function has no zeros in the slope-13 critical-strip wedge | `DimensionDomainBatch.qqrh_fourteen_of_height_band` | Slope-14 exclusion follows from a specific analytic estimate on a bounded band. The estimate is open. |

## The square-loop formula at high dimension

For the existing `PCD.pSquare`, the sequence `d * pSquare d` tends to `2 * Real.log 2` as the natural dimension tends to infinity. Thus the leading term of the formula is `(2 log 2)/d`. The finite table gives nine rigorous rounding certificates. The limit uses the analytic definition for every natural dimension. Its scope is the square-loop prediction. Identifying that prediction with a physical critical probability requires a separate result. [Original table](https://github.com/randogelist/attack-on-stokes/blob/de4f852be4ed1c6e10bf12c7e3c7881720995273/LeanCutout/ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/PCD/Q3Aggregate.lean) and [formula](https://github.com/randogelist/attack-on-stokes/blob/de4f852be4ed1c6e10bf12c7e3c7881720995273/LeanCutout/ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/PCD/Q3Defs.lean)

Differentiating `x ↦ 2^x` at zero yields `d * (root2 d - 1) → log 2`. Substitution in the existing definitions gives `d * vB d → 2 log 2` and `d * tB d → (2 log 2)/3`. The normalized ratio tends to zero while `d * tRatio d` has a finite limit. Consequently `(d - 1) * (tRatio d)^4` tends to zero, the exponential correction tends to one, and the final denominator tends to one. The proof gives an asymptotic without an explicit error rate at finite dimension. [Lean proof](companions/IsingExtension.lean)

## A finite-band reduction for the slope-14 wedge

`QQRH 14` means that for `0 < Re(s) < 1` and `|Im(s)| < 14 * |Re(s) - 1/2|`, the Riemann zeta function is nonzero at `s`. The new theorem has one hypothesis. For every `s` with `0 < Re(s) < 1` and `13/2 < |Im(s)| ≤ 7`, prove

```text
‖s * (s − 1) * completedRiemannZeta₀ s‖ < 1.
```

Every xi zero already satisfies `13/2 < |Im(s)|`. At such a zero the product in the display is exactly `−1`, which contradicts the proposed bound whenever `|Im(s)| ≤ 7`. The existing zero-height theorem then yields the wedge of slope `2 * 7`. The current uniform completed-zeta norm bound gives `(7² + 1/2) * (9/385) = 891/770 > 1` at height seven. A sharper estimate on this band would supply the missing premise. [Current height certificate](https://github.com/randogelist/attack-on-stokes/blob/de4f852be4ed1c6e10bf12c7e3c7881720995273/LeanCutout/CompilePackets/RemoteQQRH/sources/AngularMaster/AnchorHeight.lean), [height-to-wedge theorem](https://github.com/randogelist/attack-on-stokes/blob/de4f852be4ed1c6e10bf12c7e3c7881720995273/LeanCutout/CompilePackets/RemoteQQRH/sources/AngularMaster/HeightExtension.lean) and [Lean reduction](companions/QQRHExtension.lean)

## Replay against the pinned source packages

The two companions import the existing owner definitions in separate Lean 4.33.0 packages. Both use Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. Run from the root of this archive checkout with Lean 4.33.0 available. Set `PACKET_SOURCE` to the root of a separate checkout at `de4f852be4ed1c6e10bf12c7e3c7881720995273`.

```sh
repo=$(git rev-parse --show-toplevel)
work=$(mktemp -d)
companions="$repo/Local_bin/DimensionDomainBatch/companions"
packets="${PACKET_SOURCE:?set PACKET_SOURCE to the historical checkout}/LeanCutout/CompilePackets"

python3 "$packets/ProjectOwners/packet.py" stage POIsingFormula "$work/ising"
cp "$companions/IsingExtension.lean" "$work/ising/"
(
  cd "$work/ising" || exit 1
  lake build +PCD.Q3Aggregate mathlib/+Mathlib.Analysis.SpecialFunctions.Pow.Deriv mathlib/+Mathlib.Analysis.Calculus.Deriv.Slope &&
    lake env lean -o .lake/build/lib/lean/IsingExtension.olean IsingExtension.lean &&
    printf 'import IsingExtension\n#print axioms DimensionDomainBatch.ising_square_loop_high_dimension\n' | lake env lean --stdin
)

python3 "$packets/RemoteQQRH/packet.py" stage "$work/qqrh"
cp "$companions/QQRHExtension.lean" "$work/qqrh/"
(
  cd "$work/qqrh" || exit 1
  lake build +QQRH &&
    lake env lean -o .lake/build/lib/lean/QQRHExtension.olean QQRHExtension.lean &&
    printf 'import QQRHExtension\n#print axioms DimensionDomainBatch.qqrh_fourteen_of_height_band\n' | lake env lean --stdin
)
```

The Leaner replay staged both packages afresh from source revision `de4f852be4ed1c6e10bf12c7e3c7881720995273` and restored the pinned prerequisite targets with compilation disabled. It then compiled each companion and imported its binary in a fresh Lean process. Both imports reported only `propext`, `Classical.choice` and `Quot.sound`. [Source packet receipts](https://github.com/randogelist/attack-on-stokes/blob/de4f852be4ed1c6e10bf12c7e3c7881720995273/LeanCutout/CompilePackets/remote-goals.json)
