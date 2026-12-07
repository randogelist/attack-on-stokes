# A-Tierable dependency graphs

**Branch:** `main`  
**Classification:** `STATIC_DEPENDENCY_VISUALIZATION`  
**Evidence status:** diagrammatic source index only. Arrows labelled `open`,
`AX`, or `WX` are assumptions or unresolved constructions, not established
mathematical implications without their displayed premises.

The diagrams below complement the exact registers. They intentionally show
which edges are theoremic and which are supplied by visible axioms or open work
packages.

---

## 1. Canonical AX layer and MASTER_PACKAGE

```mermaid
flowchart TD
  AX[Canonical AxiomEndpointBatch<br/>10 fields]
  Q[QQRH identification]
  HB[HVR Bernstein]
  HR[HVR positive resolvent]
  PA[Principal AHVR]
  PP[Principal AHVRPNT]
  HX[H_XY package]
  CC[Riemann Cayley closure]
  CS[Structural Cayley identities]
  DG[Dirichlet-GRH identities]
  DR[Selected Dedekind RH]

  AX --> Q
  AX --> HB
  AX --> HR
  AX --> PA
  AX --> PP
  AX --> HX
  AX --> CC
  AX --> CS
  AX --> DG
  AX --> DR

  WX1{{WX_MASTER_AHVR<br/>open sector identity}}
  WX2{{WX_MASTER_EQUIVALENCE_ATLAS<br/>open pointwise atlas}}
  AHVR[AHVR formulation<br/>all six sectors]
  MASTER[MASTER_PACKAGE<br/>five formulations]
  URH[Universal RH]
  SHARP[sharp AHVRPNT]
  DICK[Dickson]
  HL[Hardy-Littlewood]
  TPC[Twin Primes]
  GOLD[Strong Goldbach]

  AX -. registered background .-> WX1
  WX1 -. open construction .-> AHVR
  WX2 -. open equivalence atlas .-> MASTER
  AHVR --> MASTER
  AHVR --> URH
  AHVR --> SHARP
  AHVR --> DICK
  AHVR --> HL
  AHVR --> TPC
  AHVR --> GOLD

  classDef ax fill:#f3e5f5,stroke:#6a1b9a;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef target fill:#ffebee,stroke:#c62828;
  class AX,Q,HB,HR,PA,PP,HX,CC,CS,DG,DR ax;
  class WX1,WX2 open;
  class URH,SHARP,DICK,HL,TPC,GOLD target;
```

Interpretation:

```text
AX does not contain any Challenger.
WX1 constructs the common AHVR sector identity.
WX2 identifies AHVR, GP, HVR, BKQR, and Herglotz pointwise.
The six Challenger arrows are theoremic after AHVR is supplied.
```

---

## 2. Selected Universal–Grand–Dedekind chain

```mermaid
flowchart LR
  DRAX[[selected Dedekind-RH AX]]
  CAX[[structural Cayley AX]]
  UGB[[Universal-Grand bridge AX]]
  DGB[[Dedekind-Grand bridge AX]]

  DED[DEDEKIND_RH K]
  DC[Dedekind Cayley zero loss]
  FC[Family Cayley zero loss]
  GRAND[GRAND_RH_PLUS F]
  UC[Universal Cayley zero loss]
  UNIVERSAL[UNIVERSAL_RH_PLUS U]
  RH[Riemann Hypothesis]

  DRAX --> DED
  CAX --> DC
  CAX --> FC
  CAX --> UC
  DGB --> DC
  DGB --> FC
  UGB --> FC
  UGB --> UC

  DED <--> DC
  DC <--> FC
  FC <--> GRAND
  FC <--> UC
  UC <--> UNIVERSAL
  GRAND --> RH

  classDef ax fill:#f3e5f5,stroke:#6a1b9a;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class DRAX,CAX,UGB,DGB ax;
  class DC,FC,UC theorem;
  class DED,GRAND,UNIVERSAL,RH target;
```

The full six-node equivalence requires both directed constructions on each
cross-family boundary. The weaker forward route requires only:

```text
positive Dedekind reduction
+ Grand-to-Universal transport
--------------------------------
DEDEKIND_RH -> GRAND_RH_PLUS -> UNIVERSAL_RH_PLUS.
```

The selected theorem `HYPOTHESIZED_UNIVERSAL_RH_PLUS_FROM_DEDEKIND_ENDPOINT`
is therefore axiom-dependent through four visible packages. It is not an
unconditional Universal-RH proof.

---

## 3. Fixed-anchor and Weil Twin Prime routes

```mermaid
flowchart TD
  AH[actual-character sharp AHVRPNT AX]
  A1[anchor summability AX]
  A2[anchor window identity AX]
  A3[cofinal shifted spectral pairs AX]
  W1[Weil zero-kernel summability AX]
  W2[Weil-band explicit formula AX]
  W3[cofinal shifted margin AX]
  RH[principal-strip RH]

  ANCHOR[exact fixed anchor]
  GP[GP tail floor]
  GGH[arithmetic GGH tail saturation]
  TPC[Twin Prime Conjecture]
  WEIL[actual Weil readout]
  MARGIN[ordered shifted margin]

  AH --> ANCHOR
  A1 --> ANCHOR
  A2 --> GP
  A3 --> GP
  GP --> GGH
  GGH --> TPC

  W1 --> WEIL
  W2 --> WEIL
  RH --> WEIL
  WEIL --> MARGIN
  W3 --> MARGIN
  MARGIN --> TPC

  classDef ax fill:#f3e5f5,stroke:#6a1b9a;
  classDef target fill:#ffebee,stroke:#c62828;
  class AH,A1,A2,A3,W1,W2,W3 ax;
  class TPC target;
```

`A3` and `W3` are TPC-strength frontier inputs under the corresponding exact
readout. They should not be counted as harmless upstream lemmas.

---

## 4. Goldbach finite identity versus positivity

```mermaid
flowchart LR
  ID[[parityEnergyIdentity AX]]
  EQ[finite parity-energy equality]
  GAP{{positive parity gap<br/>open analytic input}}
  BASE{{overlapping finite base<br/>open certificate input}}
  PAIR[prime pair for N]
  GOLD[Strong Goldbach]

  ID --> EQ
  EQ --> PAIR
  GAP --> PAIR
  PAIR --> GOLD
  BASE --> GOLD

  classDef ax fill:#f3e5f5,stroke:#6a1b9a;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef target fill:#ffebee,stroke:#c62828;
  class ID ax;
  class GAP,BASE open;
  class GOLD target;
```

Proving the finite equality removes a local research axiom but does not prove
positivity or Strong Goldbach.

---

## 5. QUANTUM_EXCLUSION and MMSM

```mermaid
flowchart TD
  LAW{{fixed Gaussian law<br/>native provider}}
  MODEL{{selected GGH model<br/>measurability}}
  NATIVE{{NativeSpine<br/>exact readout soundness}}
  IDENT{{action-domain identification}}
  ZERO{{ZeroDefect<br/>physical full mass}}
  GAP{{null regular-to-selected gap}}
  CERT[certificate mass exhaustion]
  OBS[finite-observation vanishing]
  QE[QUANTUM_EXCLUSION identity]
  COVER[CoverageRoute]
  CELL[FrontierAt]
  MMSM[MMSM all cells]

  CERT --> ZERO
  OBS --> ZERO
  QE --> ZERO
  LAW --> ZERO
  IDENT --> COVER
  ZERO --> COVER
  GAP --> COVER
  MODEL --> CELL
  NATIVE --> CELL
  COVER --> CELL
  CELL --> MMSM

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class LAW,MODEL,NATIVE,IDENT,ZERO,GAP open;
  class CERT,OBS,QE,COVER,CELL theorem;
  class MMSM target;
```

The exact bridge is:

```text
FrontierAt
  ↔ ZeroDefect AND null regular-to-selected gap,
```

under native soundness, measurability, and action-domain identification. The
identity does not supply either nullity.

---

## 6. Native GGH finite-Gram route

```mermaid
flowchart TD
  GRAPH[native graph N(u)]
  FLOW{{global C2 certificate flow}}
  COERC{{uniform finite-packet coercivity}}
  UNIQ{{native uniqueness}}
  DECAY[exponential residual decay]
  LENGTH[finite orbit length]
  ZERO[exact graph zero]
  GGH[universal exact GGH admission]
  MMSM[MMSM-type coverage]

  GRAPH --> FLOW
  GRAPH --> COERC
  FLOW --> DECAY
  COERC --> DECAY
  DECAY --> LENGTH
  LENGTH --> ZERO
  UNIQ --> ZERO
  ZERO --> GGH
  GGH --> MMSM

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class FLOW,COERC,UNIQ open;
  class DECAY,LENGTH,ZERO theorem;
  class GGH,MMSM target;
```

The final arrow is one-way in strength. Measure-one MMSM does not imply
universal pointwise GGH admission.

---

## 7. PLSI, Grand RH, Fourier moments, and AAUR

```mermaid
flowchart TD
  PAD{{Poisson-Lelong analytic providers}}
  GAD{{exact global family adapter}}
  LAD{{exact local Satake adapter}}
  HST{{HVR-Satake cofinal transport}}
  ARE{{AHVRPNT family resolvent exhaustion}}
  ALIGN{{arithmetic/PLSI alignment}}
  COV{{exact and exhaustive automorphic coverage}}
  CONT{{continuation and zero-correspondence exactness}}
  ARITH{{universal prime-Laguerre arithmetic estimate}}

  PLSI[global PLSI conservation]
  GRAND[GRAND_RH_PLUS]
  LOCAL[local PLSI conservation]
  RAM[unramified Ramanujan]
  FIN[finite prime-Laguerre bound]
  WL1[WeightedL1]
  WL2[WeightedL2]
  TOE[Positive Toeplitz]
  CIRCLE[positive circle moments]
  AAUR[arithmetic unitary resolvent]
  COMPLETED[completed Grand RH on covered universe]
  RAWX[raw normalized HVR moment lift]
  OBSTRUCT[normalization obstruction]

  PAD --> PLSI
  GAD --> PLSI
  PLSI <--> GRAND
  LAD --> LOCAL
  LOCAL <--> RAM
  HST --> RAM
  ARE <--> PLSI
  ALIGN --> FIN
  FIN <--> PLSI
  ARITH --> FIN

  FIN <--> WL1
  WL1 <--> WL2
  WL2 <--> TOE
  WL2 <--> CIRCLE
  WL2 <--> AAUR

  COV --> COMPLETED
  CONT --> COMPLETED
  WL2 <--> COMPLETED
  AAUR <--> COMPLETED

  RAWX --> OBSTRUCT

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  classDef obstruction fill:#eceff1,stroke:#37474f;
  class PAD,GAD,LAD,HST,ARE,ALIGN,COV,CONT,ARITH open;
  class PLSI,LOCAL,FIN,WL1,WL2,TOE,CIRCLE,AAUR theorem;
  class GRAND,RAM,COMPLETED target;
  class RAWX,OBSTRUCT obstruction;
```

The green equivalence nodes are theoremic only relative to the displayed
provider interfaces. The central open arithmetic frontier can be presented as
any of the equivalent fixed-sequence conditions

```text
finite prime-Laguerre subexponential bound
WeightedL1
WeightedL2
PositiveToeplitz
positive circle moments
AAUR.
```

For actual all-automorphic Grand RH, the universal estimate, exact data
coverage, continuation, and zero-correspondence packages remain additional
inputs.

The normalization-obstruction branch records that raw equality between the
prime-Laguerre sequence and the historical probability-normalized HVR moments
cannot be universal under the registered zeroth-moment normalization. This
rules out that shortcut but not renormalized HVR domination, circle moments, or
AAUR.

---

## 8. Evidence graph

```mermaid
flowchart LR
  SOURCE[prepared source]
  WORK[native work pass]
  CERT[final certification]
  DB[database admission]
  PUB[authorized publication]

  SOURCE --> WORK --> CERT --> DB --> PUB
```

No reverse arrow is permitted. In particular:

```text
source publication != native work pass
compiler exit zero != final certification
final certification != database admission
database admission != authorized publication for another theorem or commit.
```

Historical receipts remain attached to their exact source revisions and targets.
