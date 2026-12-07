# MASTER_PACKAGE sampled-Herglotz frontier V13

**Branch:** `main`  
**Classification:** `STATIC_DEPENDENCY_REFINEMENT / CURRENT_FRONTIER`  
**Inspected source through:** `5d5606fa00be5c604e013d4abd6ee89a4cb2500f`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** prepared source only. No native work pass, final
certification, database admission, or theorem-binary publication is claimed for
this V13 source by this register.

This file supersedes V12 as the current MasterPackage representation frontier.
V12 reduced the master capstone to six sector obligations and three
representation/coordinate inputs. V13 further decomposes the final opaque
BKQR/Herglotz equivalence.

The current unresolved direction is now one-way:

```text
BKQR moment towers -> full Herglotz profile convergence.
```

The reverse implication is theoremic after exact coordinate sampling.

---

## 1. V12 core retained

V13 keeps the sharp V12 sector and AX reduction:

```text
arbitrary MinimalAXInputs carrier;
SixSectorObligationsMinimal;
AHVR ↔ GP in every sector;
GPTraceHausdorffIdentification.
```

The registered wrapper continues to fix only the structural Cayley endpoint.
Principal AHVRPNT and HVR Bernstein remain optional discharge routes for the
one-point and twin sector propositions, not dependencies of the core capstone.

The six sectors remain:

```text
zeroLine
onePoint
affineCorrelation
affineTail
twinPair
goldbachReflection.
```

---

## 2. Marked BKQR/Herglotz sampling coordinates

Source:

```text
sieg-und-heil/MasterPackage/BKQRHerglotzSamplingRib.lean
```

The two BKQR towers are embedded into fixed, disjoint coordinates of one complex
Herglotz profile:

```lean
plusSample m  =  m
minusSample m = -(m+1).
```

Nonnegative integers encode the plus-moment tower. Negative integers encode the
first-difference tower.

The exact coordinate package is:

```lean
BKQRHerglotzSamplingIdentification B H.
```

Its fields are only equalities:

```text
Re H.profile(sector,r,plusSample m)
  = B.plusMoment(sector,r,m);

Re H.profile(sector,r,minusSample m)
  = B.minusMoment(sector,r,m);

Re H.targetProfile(sector,plusSample m)
  = B.plusTarget(sector,m);

Re H.targetProfile(sector,minusSample m)
  = B.minusTarget(sector,m).
```

No convergence or analytic reconstruction is hidden in this structure.

---

## 3. Theoremic Herglotz-to-BKQR direction

Given exact sampling, pointwise Herglotz convergence can be evaluated at the
marked coordinates. Continuity of the complex real-part map then yields
convergence of both BKQR towers.

The pointwise theorem is:

```lean
HERGLOTZ_AT_TO_BKQR_AT_OF_SAMPLING.
```

The full-formulation theorem is:

```lean
HERGLOTZ_FORMULATION_TO_BKQR_FORMULATION_OF_SAMPLING.
```

Thus the direction

```text
Herglotz -> BKQR
```

is no longer a work input once the exact sampling equalities are supplied.

---

## 4. Sole remaining analytic reconstruction direction

The open global analytic interface is:

```lean
structure BKQRToHerglotzReconstruction B H where
  reconstruct :
    ∀ sector, BKQRAt B sector -> HerglotzAt H sector.
```

This direction must reconstruct convergence of the entire analytic profile from
both moment towers. It is not derivable merely by evaluating finitely or
countably many marked coordinates without a suitable analytic uniqueness and
compactness theorem.

The exact remaining provider is therefore:

```text
BKQR -> Herglotz.
```

---

## 5. Reassembled equivalence

Exact sampling plus the one-way analytic reconstruction gives:

```lean
BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
```

and at the full formulation level:

```lean
BKQR_FORMULATION_IFF_HERGLOTZ_FORMULATION_OF_SAMPLING_AND_RECONSTRUCTION.
```

The equivalence is theoremic relative to two conceptually different inputs:

```text
exact coordinate identification;
one-way analytic reconstruction.
```

This is strictly more informative than treating the entire `iff` as one opaque
work field.

---

## 6. Five-formulation packet V5

Source:

```text
sieg-und-heil/MasterPackage/FiveFormulationsV5.lean
```

The representation packet is:

```lean
ReducedFiveFormulationEquivalenceInputV5.
```

Its fields are exactly:

```text
WX_AHVR_IFF_GP;
GP_HVR_IDENTIFICATION;
BKQR_HERGLOTZ_SAMPLING;
WX_BKQR_TO_HERGLOTZ.
```

The middle ribs remain theoremic:

```text
GP ↔ HVR
  from exact trace/Hausdorff coordinates;

HVR ↔ derived BKQR
  from the Hausdorff moment construction.
```

The last rib is now reconstructed from exact sampling and the one-way
BKQR-to-Herglotz provider.

Named closure roots:

```lean
REDUCED_FIVE_FORMULATION_CLOSURE_V5
REGISTERED_MINIMAL_AX_REDUCED_FIVE_FORMULATION_CLOSURE_V5.
```

---

## 7. Public front door V13

Source:

```text
sieg-und-heil/MasterPackage/PublicFrontdoorV13.lean
```

The generic capstone is:

```lean
MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13.
```

Its exact input classes are:

```text
one explicit MinimalAXInputs carrier;
six concrete sector obligations;
AHVR ↔ GP in every sector;
exact GP/HVR coordinate identification;
exact BKQR/Herglotz sampling equalities;
one-way BKQR -> Herglotz reconstruction.
```

Its result includes:

```text
the minimal five-formulation MasterPackage;
all six Challengers;
the six-sector normal form;
the theoremic GP/HVR equivalence;
the theoremic HVR/BKQR equivalence;
the theoremic Herglotz -> BKQR sampling implication;
the reassembled BKQR ↔ Herglotz equivalence.
```

The registered theorem is:

```lean
REGISTERED_MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13.
```

It fixes only `REGISTERED_MINIMAL_AX_INPUTS`, hence only the structural Cayley
identity package.

---

## 8. Frontier normal form V5

Source:

```text
sieg-und-heil/MasterPackage/FrontierV5.lean
```

The exact frontier object is:

```lean
MASTER_FRONTIER_V5 U G M HERGLOTZ AX.
```

Its fields are:

```text
SECTORS;
WX_AHVR_IFF_GP;
GP_HVR_IDENTIFICATION;
BKQR_HERGLOTZ_SAMPLING;
WX_BKQR_TO_HERGLOTZ.
```

Notably absent is a reverse `Herglotz -> BKQR` frontier field. That direction is
proved from sampling.

The capstones are:

```lean
MASTER_FRONTIER_V5_CLOSES_V13
REGISTERED_MASTER_FRONTIER_V5_CLOSES_V13.
```

---

## 9. Current sharp dependency statement

The strongest current MasterPackage statement is:

```text
structural Cayley carrier
+ six concrete sector obligations
+ AHVR/GP pointwise equivalence
+ GP/HVR exact coordinate identification
+ BKQR/Herglotz exact marked-coordinate sampling
+ one-way BKQR -> Herglotz analytic reconstruction
--------------------------------------------------
minimal five-formulation MASTER_PACKAGE
+ Universal RH
+ sharp AHVRPNT
+ Dickson
+ Hardy–Littlewood
+ Twin Primes
+ Strong Goldbach.
```

The following are theoremic after the displayed inputs:

```text
GP ↔ HVR;
HVR ↔ derived BKQR;
Herglotz -> BKQR;
full BKQR ↔ Herglotz.
```

The two remaining genuinely logical/analytic representation frontiers are:

```text
AHVR ↔ GP, sector by sector;
BKQR -> Herglotz analytic reconstruction.
```

The coordinate identifications remain exact mathematical construction tasks.

---

## 10. Evidence boundary

The branch includes a V13 top-down audit source. Source inclusion and
`#print axioms` commands are not a native work pass.

This register does not claim that a V13 immutable request was submitted or
finished. Any later native evidence must be bound to the exact source commit,
package, target, worker, run, and attempt.

Earlier V10 and Frontier V3 requests remain historical `SUBMITTED / UNKNOWN`
records and do not verify V13.