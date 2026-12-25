# mo-152672 proof spine

## Frozen root

The public endpoint remains `OMA.S_mo_152672.mainStatement` in
`Mo152672/Main.lean`. Its proposition is unchanged. The package root
`Mo152672.lean` is an import aggregation target, not a proof of the root.

## Verified baseline

- Source revision: `7b7aaee17a50cc998964c20089dce0933467c924`
- Leaner-07 run: `51741918980`
- Request: `mo152672-transport-diagonal-e07-20261225-r13`
- Target: `+Mo152672:leanArts`
- Toolchain: Lean 4.33.0
- Result: native package build PASS, exit code 0.

This certifies compilation of the source modules at that exact revision.
It does not certify the Sobolev approximation theorem. S04, S09 and S10
contain goal/contract definitions; compilation of those definitions is
not proof of the goals they describe.

## Revised dependency spine

```text
Frozen endpoint: InWkpLoc -> existence of globally smooth local approximants
|
+-- B1: Compact localization
|   +-- S01 CompactExhaustion
|   +-- S02 SmoothPlateauCutoff
|
+-- B2: Ordered weak calculus
|   +-- S03 partialIter fold convention
|   +-- S04a Smooth pointwise product rule             [SOURCE; compile pending]\n|   +-- S04a Smooth pointwise product rule             [SOURCE; compile pending]\n|   +-- S04b partialIter single-coordinate adapter    [COMPILED]\n|   +-- S04c first-order weak product theorem           [COMPILED; explicit hypotheses]\n|   +-- S04d cutoff-test support lemmas                 [SOURCE; compile pending]\n|   +-- S04e localized product integrability            [CORRECTED SOURCE; compile pending]\n|   +-- S04f bounded smooth coefficient MemLp           [COMPILED]\n|   +-- S04g cutoff derivative L-infinity               [CORRECTED; pending]\n|   +-- S04h InWkpLoc integrability bridge                [CORRECTED; pending]\n|   +-- S04i automatic coefficient/support inputs         [SOURCE; pending]\n|   +-- S04j automatic first-order integrability          [SOURCE; pending]\n|   +-- S04k first-order weak localization theorem        [SOURCE; pending]\n|   +-- B2a First-order weak product rule             [OPEN]
|   +-- B2b Ordered higher-order Leibniz induction    [WX; abstract Lean core authored]
|   +-- B2c Global weak localization                  [OPEN; S04 is only its goal]
|
+-- B3: Global integrability and regularization
|   +-- S05 bounded L-infinity multiplier on Lp       [COMPILED LEMMA]
|   +-- S06 translation continuity in finite Lp       [COMPILED LEMMAS]
|   +-- S07 normalized bump / pointwise anchor        [COMPILED; not Lp convergence]
|   +-- S07b strong Lp approximate identity           [OPEN]
|   +-- S08 smooth convolution adapter                 [COMPILED LEMMA]
|   +-- B3a weak derivative transport                 [OPEN; S09 is only its goal]
|
+-- B4: Diagonal assembly
|   +-- S10 finite derivative-index family             [COMPILED CONTRACT]
|   +-- B4a common scale from finitely many Lp limits  [OPEN]
|   +-- B4b exhaustion diagonal                        [OPEN]
|
+-- Root: construct u_n and prove the exact mainStatement [OPEN]
```

## Corrections to the previous spine

1. S07 is not a strong-Lp approximate identity theorem. It proves the
   shrinking-radius fact and a pointwise convolution convergence anchor
   for continuous functions. The general finite-p Lp convergence is a
   separate open endpoint, S07b, to be proved from S06 and the integral
   translation-average estimate.
2. S04's `GlobalWeakLocalizationGoal` is a proposition describing the
   desired result. It is not a theorem deriving that result from
   `HasWeakPartial`. Split its proof into first-order product, ordered
   induction, and the final cutoff-supported global test argument.
3. S09's `WeakConvolutionTransportGoal` is also only a proposition.
   The proof must establish differentiability under the integral with
   explicit integrability/dominating hypotheses, then invoke global weak
   integration by parts on the translated reflected kernel. Do not infer
   transport from the goal definition.
4. S10's finite index set is a compiled finite container. It does not yet
   prove common-scale selection or exhaustion diagonal cofinality.

## Next implementation order

### Batch A — first-order weak product bridge\n\nSee `B2A_FIRST_ORDER_WEAK_LOCALIZATION.txt` for the derivation and source anchors. S04a isolates the smooth pointwise product rule; S04b attempts the exact single-coordinate `partialIter` adapter. S04a is COMPILED (run `51742540198`). S04b and S04c both COMPILED in run `51742993421` (request r3, exit 0). S04c proves the first-order weak product identity given explicit support and integrability hypotheses. S04d/S04e add support and finite-measure integrability adapters; their new request is pending. The distributional proof still requires integral/support justifications.

For a coordinate i and test function φ, use χφ in the original weak
identity. Establish:

`∫ ((∂ᵢχ)u + χDᵢu) φ = -∫ χu (∂ᵢφ)`

under explicit hypotheses:
- χ is smooth with compact support contained in Ω;
- φ is smooth and compactly supported;
- the relevant local Lp representatives are locally integrable;
- all integrals are justified on a compact subset of Ω containing
  `tsupport χ ∩ tsupport φ`.

Do not assume the derivative family has commuting mixed derivatives.
Only permute derivatives of χ and φ, where smoothness justifies it.

### Batch B — ordered higher derivatives\n\nSee `B2B_ORDERED_HIGHER_LEIBNIZ.txt`. B2bA_OrderedWordLeibniz.lean's r12 build failed because the calc referenced hsum without declaring it in the current source. r13 inserts the explicit list-induction lemma. B2bB restricts coordinate differentiation to the smooth scalar subring; B2bC is the exact fold adapter; B2bD is the smooth mixed-partial commutation candidate. r13 awaits a worker run. B2b remains WX. Native `iteratedDeriv_mul` is a one-dimensional cross-check; `norm_iteratedFDeriv_mul_le` is only an inequality and is not a substitute.

Induct over the exact `List.finRange d` fold and the repeated coordinate
iteration in `partialIter`. Keep the derivative order fixed. Prove the
coordinatewise binomial recurrence before rewriting it as the product
multi-index sum used by `localizedDerivative`.

### Batch C — strong Lp approximate identity

Use the compiled translation continuity S06 and prove the Bochner/integral
norm estimate for the normalized bump:
`‖ρₙ * f - f‖ₚ ≤ ∫ ρₙ(y) ‖T_y f - f‖ₚ dy`.
Then use support shrinking and continuity at zero. Pointwise convergence
for continuous functions is not a substitute.

### Batch D — weak convolution transport

For each α, prove the exact ordered derivative transport from global weak
localization. State all integrability and kernel smoothness assumptions
explicitly. Avoid applying the weak identity to a test function until its
compact support and smoothness have been established.

### Batch E — root assembly

For each exhaustion stage choose a cutoff, mollify, and choose one radius
for the finite set of α with |α|≤k. Diagonalize over stages and tolerances.
Finally prove convergence on an arbitrary compact V⊂Ω by eventual
exhaustion containment and the local identity χ=1 near V.

## Evidence vocabulary

- COMPILED: the exact source revision passed the native Lean build.
- PROVED: a Lean theorem declaration with a kernel-checked proof exists.
- GOAL/CONTRACT: a proposition or structure describing a future proof.
- OPEN: no proof is present.
- ROOT PASS: only after the actual `main : mainStatement` theorem compiles.

No `sorry`, new axiom, or replacement of the frozen endpoint is permitted.\n\nLatest first-order proof source: `652c98ba46501a4d302911ead129f37b6b4a5c31` (S04a–S04c compiled). First S04d/S04e request failed only in S04e's finite-sum family binder; S04d compiled. Corrected S04e source is at `862fc974897a38017a0f5f606c56cc0364ffa4b6`, with request r2 running on `51744052156` at last observation. S04f/S04g add bounded coefficient and cutoff-derivative L-infinity bridges. Run `51744398728` confirmed S04f PASS but S04g failed on the continuity proof; corrected using the project's native `continuous_fderiv` pattern. Run `51744632513` confirmed the initial S04h failed because its product order did not match S04e's `a*f` convention. S04h now uses commutativity. S04i derives all three coefficient L-infinity inputs and support containment; S04j combines them into an automatic first-order integrability theorem. Latest first-order repair request r5 is running: `mo152672-b2a-localization-repair-e07-20261225-r5`, run `51745381845` failed on the support and IntegrableOn details; r6 source `46ba236f560e02f6cb317857179f894ff6629a5c` is queued as run `51745628247`. r3/r4/r5/r6 exposed support and integrability coercion issues. Run `51746006173` established S04h PASS but S04i failed: the derivative-zero equality needed `congrArg` on the continuous linear map, and two support proofs referenced topology notation without importing it. S04i is corrected using `congrArg` and `subset_tsupport`. r8 now includes this correction and the abstract B2b theorem; run `51746646417` queued. B2b dossier: `B2B_ORDERED_HIGHER_LEIBNIZ.txt` (WX, not closed).\n\nLatest B2a source: `1dad962daf52e2984c7124ae556e4946ce842175`. Request `mo152672-b2a-e07-20261225-r1` is published; its worker run is not yet observable.


## CI repair batch r13 (2026-12-25)

Static review of the r12 source found two precise Lean API/proof-shape
risks and corrected them:
- B2bA: the induction goal after applying additivity is
  `List.map D (List.map term splits)`; the previous hmap/calc began at
  `List.map (D ∘ term) splits`. The new proof explicitly rewrites
  `List.map_map` inside hmap and keeps the calc left-hand side aligned
  with the actual goal.
- B2bD: the native project precedent uses
  `(isSymmSndFDerivAt ...).eq _ _`; the module now follows that exact
  API shape.

Source commit: `089a76ca534439c7e47fe5728bbcbed98641df83`.
Request: `mo152672-ci-repair-e07-20261225-r13`, published in
`randogelist/test` at `69b993e1e6f38b893125402cbf85c4b388aa9295`.
Worker/target: Leaner-07 / `+Mo152672:leanArts`.

No CI status was polled after publication, per the no-polling constraint.
Compilation state for r13 is therefore UNKNOWN until a separately supplied
result is available.


## Latest CI repair note

The last available native diagnostics (r10) identified the B2bA list-sum
calc and S04j restricted-measure proof. Source-only repairs have now been
made to B2bA, S04j, B2bC (iterate orientation), and B2bD (native Hessian
symmetry pattern). The current package root imports these modules.

Latest source commits:
- B2bA `a189f11531e0d8fa0c64905d554b11bd60f03136`
- S04j `5fbb9583df0073dab67500fa68a9fe10a169facf`
- B2bC `089b8db7f1acdf32bd8cf1d315d48577133924a5`
- B2bD `22a6241cf185502850cdf3cfb2c190bbd2242ac1`

No fresh compilation request has been sent. The available tool inventory
does not expose the authenticated private compiler endpoint required by
the compiler-route contract. Do not substitute GitHub Actions scheduling
or local Lean execution. Compilation state for these latest edits is
UNKNOWN; they are not PASS evidence.
