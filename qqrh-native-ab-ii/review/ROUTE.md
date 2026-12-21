# Native proof and certificate review

## Part A

[The wedge](../qqrh-part-a/AngularMaster/QQRHGeometry.lean) excludes a zeta zero in the open critical strip when the absolute imaginary part is smaller than the slope times the absolute distance of the real part from 1/2. [The cofinal criterion](../qqrh-part-a/RHMaster/QQRHClosure.lean) supplies a slope above each positive bound. Monotonicity then supplies every positive slope. The original contradiction chooses the slope (|Im s| + 1) / |Re s − 1/2| at an off-line zero.

[CapWedge](../qqrh-part-a/QQRH_PartA/Spine/CapWedge.lean) uses the strip bound and reflection through [the shared xi argument](../qqrh-part-b/AngularMaster/ZeroGeometry.lean). This supplies all slopes and hence cofinal slopes independently of the score. The frozen projection `cofinal_of_CX_this` remains a separate consequence. The entry does not use it to supply cofinality.

## Part B

[The fixed proposition](../qqrh-part-b/CX_this.lean) requires Jump14, its infinite form, the equivalence of Factor16 and RH, and Factor16 for the chosen score. [The score](../qqrh-part-b/QQRH_PartB/Spine/Score.lean) keeps the original rational approximations and thresholds. [Term rounding](../qqrh-part-b/QQRH_PartB/Spine/TermProof.lean), the [Gaussian budget](../qqrh-part-b/QQRH_PartB/Spine/Budget.lean) and [Abel reduction](../qqrh-part-b/QQRH_PartB/Spine/AbelReduction.lean) lead to [eventual vanishing](../qqrh-part-b/QQRH_PartB/Spine/Threshold.lean) and [Factor16](../qqrh-part-b/QQRH_PartB/Spine/Factor.lean).

[RawEndpoint](../qqrh-part-b/QQRH_PartB/Spine/RawEndpoint.lean) constructs the equivalence using `fun _ => reflectCap` and `fun _ => hf`. Each direction already has its conclusion by a separate argument. The final [Part A implication](../qqrh-part-a/QQRH_PartA/main.lean) is still `fun _ => rh_of_cofinal`. Part B is supplied and recorded, but the score alone does not establish RH.

## Jump14 table

The [checker](../qqrh-part-b/QQRH_PartB/Spine/Jump.lean) keeps the original 9,240 residue classes. The five moduli 8, 3, 5, 7 and 11 are pairwise coprime and multiply to 9,240. An admissible residue is 1 or 7 modulo 8 and nonzero modulo each odd factor. There are exactly 2 × 2 × 4 × 6 × 10 = 960 possibilities.

For each admissible a take the digits floor((a mod 8)/4), (a mod 3) − 1, (a mod 5) − 1, (a mod 7) − 1 and (a mod 11) − 1. Their mixed-radix index is unique by the Chinese remainder theorem. [The slot map](JUMP.tsv) gives each admissible row, its slot, label and successors, with each successor recorded as multiplier k and residue (2ka + 1) mod 9240.

| Quantity | Native I | Native II |
|---|---:|---:|
| Stored five-bit labels | 9,240 | 960 |
| Logical storage in bits | 46,200 | 4,800 |
| Hexadecimal digits | 11,550 | 1,200 |
| Rows in the visible proof predicate | 9,240 | 9,240 |

The lookup returns zero outside the admissible rows. Every definition and proof from `localTest` to the end of Jump.lean is byte-identical to the original. An independent integer calculation compared all 16,384 inputs in the checker's traversal, including padding. It also recomputed all labels over 28 rounds and checked 855 admissible transitions. No label differed. This does not predict the runtime of the unchanged Lean checker.

## Shared arithmetic

[CompactPrimeError](../rh-red/RHNative/CompactPrimeError.lean) supplies the Alpöge-derived estimate used by [fixedBound](../rh-red/RHInterchange.lean). [The cap](../rh-red/RHRed/LocalCap.lean) uses it at modulus 18480 to obtain X^Re(z) ≤ 2√X. For δ = Re(z) − 1/2 > 0, the scale exp(4 + 2/δ) forces 4δ + 2 ≤ log 2, a contradiction. Both [reflection](../qqrh-part-b/QQRH_PartB/Spine/Cap.lean) and the wedge use this estimate. [The Gaussian wave bound](../qqrh-part-b/QQRH_PartB/Spine/GaussianWave.lean) also uses the cap.

The explicit formula now reuses the project disc estimate at radii 4/5 and 14/15 scaled by 15/4, the existing summation bound after shifting the zero term, and the original finite-window inequalities. These changes and the merged interval proofs require fresh Lean verification.
