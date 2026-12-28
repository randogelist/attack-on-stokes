# Dimensional and domain extensions of the checked endpoints

This research batch starts from `attack-on-stokes/main` at `de4f852b`. Sixteen targets cover public M01–M09, the four Mejor checkpoints, the Major_Major fixed-law question, and two external cutouts. The [target register](batch.json) records the source evidence, proposed scope, open obligations and supporting Lean results. The [verification record](verification.json) identifies the theorem binaries checked in Leaner.

The source comes from local commit `15c0d9053254fdceefdc7fe5d01bd51d456252a1`. The original path was `endpoints/DimensionDomainBatch`. Links to other projects use the historical base revision. The Lean sources and verification records are unchanged.

## Which extension to start with

**Start with the three-torus of side L > 0.** The unit-torus QFB theorem already tracks each Leray–Hopf path, its safe cutoff and its strict restarts. The new scalar theorem proves that the cutoff scales correctly under the isotropic change of units. The next physical endpoint is a bidirectional transport of weak paths, gradients and competitors. A nonzero exact shear supplies a smooth test solution at any L. [Mejor targets](Mejor.md) · [Shear solution](DimensionDomainBatch/Shear.lean)

**For a genuinely different domain, start with a rectangular torus times one Euclidean line.** The compact zero mode has continuous frequencies arbitrarily close to zero on a set of positive measure. The proposed Stokes space retains an inhomogeneous low-frequency norm. This is a concrete test of which periodic estimates carry over before constructing the physical pressure, trace and response. [M01–M04](EarlySpine.md)

| Target family | Proposed domain or dimension | What Lean checked in this batch |
| --- | --- | --- |
| Major M01–M04 · representation, fidelity, regularity, Hilbert graph | Rectangular tori of any finite dimension, the full cylinder, and a bounded no-slip Stokes test | Sharp rectangular spectral gap, mixed low-frequency obstruction and an explicit smooth unforced solution on the periodic cover. [Early spine](EarlySpine.md) |
| Major M05–M08 · local Lie geometry, density, coverage and obstruction | Mixed solenoidal data and restricted planar lifts on ℝ² × (ℝ/Lℤ) | The guide specifies target estimates and first tests. Universal exact admission and existence of a physical obstruction are separate open targets. [Late spine](LateSpine.md) |
| Major M09 · forced FDSN | Compact transverse products and localized lifts into unbounded transverse directions | Finite transverse volume multiplies the energy. A positive energy floor on arbitrarily late disjoint cells forces infinite total energy. Full target competitor comparison remains open. [Forced lifts](LateSpine.md#forced-m9) |
| Mejor · QFB, domain equivalence, Weak Fourierman, Measureman | Rescaled cubes, rectangular tori, mixed domains and dimensions above four | The QFB cutoff scaling, the critical orders, and a single-mode obstruction to energy-plus-one-gradient control for **every d ≥ 5**. The four physical extensions retain their own hypotheses. [Mejor proposals](Mejor.md) |
| Major_Major · Strong Measureman | Fixed Gaussian pairs on homothetic tori or on different domains | Almost-sure admission transfers under explicit domination or coupling hypotheses. An omitted transverse mode can obstruct domination. The physical laws, comparisons and global admission remain to be established. [Fixed-law targets](StrongMeasureman.md) |
| Ising and QQRH | Natural dimensions tending to infinity and a larger zeta wedge | The q = 3 square-loop formula satisfies d · pSquare(d) → 2 log 2. A sharper estimate on 13/2 < abs(Im s) ≤ 7 suffices for the slope-14 wedge. The Ising conclusion concerns the analytic formula. The QQRH estimate remains open. [External endpoints](AdditionalEndpoints.md) |

## An exact test field

For directions i ≠ j, put k = 2π/Lⱼ and set uᵢ(t,x) = A exp(−νk²t) sin(kxⱼ), with every other velocity component zero and pressure constant. Lean checks joint smoothness, periodicity under independent integer-period translations, zero divergence, zero advection and pointwise momentum balance on the cover. At xⱼ = Lⱼ/4 the field stays nonzero at every finite time for A ≠ 0, and decays as time tends to infinity for ν > 0. This gives test data for the proposed rectangular readout and Stokes graph. A native GGH witness would additionally need exact trace, pressure convention and membership in the project's trajectory space. [Shear.lean](DimensionDomainBatch/Shear.lean)

## Replay

From this directory, with Lean 4.33.0 available, run

```sh
lake build
lake env lean --stdin <<'LEAN'
import DimensionDomainBatch
#print axioms DimensionDomainBatch.Shear.unforced_balance
#print axioms DimensionDomainBatch.Continuation.highDimensionalModeObstruction
#print axioms DimensionDomainBatch.FixedLaw.admissionOfWindowCoupling
LEAN
```

The two companion modules use their original Ising and QQRH definitions in separate pinned packages. The companion guide includes their exact staging, build and fresh import commands. [Companion replay](AdditionalEndpoints.md#replay-against-the-pinned-source-packages)

The original dimensional register already proposes Tᵈ and ℝᵈ for d = 2, 3, 4 and d ≥ 5. The public bridge meter at this snapshot reports 66 of 69 scheduled bridges closed under their stated hypotheses. The Major_Major register records zero verified entries for its fixed-law family. The local verification count applies only to the named Lean results listed in this batch. [Original dimensional register](https://github.com/randogelist/attack-on-stokes/blob/de4f852be4ed1c6e10bf12c7e3c7881720995273/endpoints/CHECKPOINT_DIMENSIONAL_ENDPOINTS.md) · [Public bridge evidence](https://github.com/randogelist/attack-on-stokes/blob/de4f852be4ed1c6e10bf12c7e3c7881720995273/endpoints/MAIN_FRONTIER.json) · [Strong Measureman register](https://github.com/randogelist/attack-on-stokes/blob/de4f852be4ed1c6e10bf12c7e3c7881720995273/endpoints/STRONG_MEASUREMAN_THEOREMS.json)
