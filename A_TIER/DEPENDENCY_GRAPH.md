# A-Tierable dependency graphs

**Branch:** `main`  
**Classification:** `STATIC_DEPENDENCY_VISUALIZATION`  
**Evidence status:** diagrammatic source index only. Arrows labelled `open`,
`AX`, `WX`, `provider`, or `optional route` are not established target
inhabitants without their displayed premises.

The diagrams show theoremic composition separately from visible axioms,
research frontiers, physical object identification, and evidence stages.

---

## 1. Canonical registry versus MasterPackage V12

```mermaid
flowchart TD
  BATCH[Canonical AxiomEndpointBatch<br/>10 project fields]
  Q[QQRH]
  HB[HVR Bernstein]
  HR[HVR resolvent]
  PA[Principal AHVR]
  PP[Principal AHVRPNT]
  HX[H_XY]
  CC[Cayley closure]
  CS[Structural Cayley]
  DG[Dirichlet-GRH identities]
  DR[Selected Dedekind RH]

  BATCH --> Q
  BATCH --> HB
  BATCH --> HR
  BATCH --> PA
  BATCH --> PP
  BATCH --> HX
  BATCH --> CC
  BATCH --> CS
  BATCH --> DG
  BATCH --> DR

  MIN[MinimalAXInputs<br/>structural Cayley only]
  SIX{{Six sector obligations}}
  AG{{AHVR iff GP<br/>each sector}}
  GH{{GP/HVR exact coordinates}}
  BH{{BKQR iff Herglotz<br/>each sector}}
  MASTER[Minimal five-formulation<br/>MASTER_PACKAGE]
  CH[Six Challengers]

  CS --> MIN
  MIN --> SIX
  SIX --> MASTER
  AG --> MASTER
  GH --> MASTER
  BH --> MASTER
  MASTER --> CH

  PP -. optional one-point discharge .-> SIX
  HB -. optional twin discharge .-> SIX

  classDef registry fill:#f3e5f5,stroke:#6a1b9a;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class BATCH,Q,HB,HR,PA,PP,HX,CC,CS,DG,DR,MIN registry;
  class SIX,AG,GH,BH open;
  class MASTER theorem;
  class CH target;
```

The ten-field batch is a project registry. The V12 capstone does not consume all
of it. The registered V12 wrapper fixes only the structural Cayley package.
Principal AHVRPNT and HVR Bernstein are optional constructions of the one-point
and twin sector fields.

Current roots:

```text
MASTER_PACKAGE_SIX_SECTOR_PUBLIC_CONDITIONAL_CLOSURE_V12
ENDPOINT_PARAMETRIC_CLOSURE_FACTORS_THROUGH_V12
REGISTERED_MASTER_PACKAGE_SIX_SECTOR_PUBLIC_CONDITIONAL_CLOSURE_V12.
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

The full equivalence needs both directed constructions on each cross-family
boundary. The weaker forward route requires positive Dedekind reduction and
Grand-to-Universal transport only.

The selected Universal-RH-plus inhabitant is axiom-backed through the four
visible packages shown above.

---

## 3. PLSI, Grand RH, Fourier moments, and AAUR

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
  ARITH{{universal prime-Laguerre estimate}}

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
  COMPLETED[completed Grand RH]
  RAWX[raw normalized HVR moment lift]
  OBSTRUCT[zeroth-moment obstruction]

  PAD --> PLSI
  GAD --> PLSI
  PLSI <--> GRAND
  LAD --> LOCAL
  LOCAL <--> RAM
  HST --> RAM
  ARE <--> PLSI
  ALIGN --> FIN
  ARITH --> FIN
  FIN <--> PLSI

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

The fixed-sequence Fourier/moment nodes are theoremically equivalent under their
stated analytic interfaces. The all-automorphic arithmetic estimate, actual
coverage, continuation, and zero correspondence remain open.

Raw equality with probability-normalized HVR moments is obstructed at the
zeroth moment under the registered normalization. Renormalized domination,
circle moments, and AAUR remain viable.

---

## 4. Fixed-anchor and Weil Twin Prime routes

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
readout. They are not harmless normalization lemmas.

---

## 5. Goldbach equality versus positivity

```mermaid
flowchart LR
  ID[[parityEnergyIdentity AX]]
  EQ[finite parity-energy equality]
  GAP{{positive parity gap}}
  BASE{{overlapping finite base}}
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

Proving the finite equality removes one local research axiom but does not prove
positivity or Strong Goldbach.

---

## 6. Periodic NSE action, QFB, and regularity

```mermaid
flowchart TD
  COMP{{native action comparison}}
  LIFE[maximal lifetime]
  ACTION[finite projected action at T]
  TOP[infinite action at T]
  X[cofinal-horizon action domain]
  REG[ordinary global regularity]
  QFB[finite action on QFB window]
  UNIQUE[global pair uniqueness]

  COMP --> ACTION
  COMP --> TOP
  ACTION <--> LIFE
  TOP <--> LIFE
  X <--> REG
  QFB <--> REG
  REG --> UNIQUE

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class COMP open;
  class ACTION,TOP,X,QFB,UNIQUE theorem;
  class LIFE,REG target;
```

The exact roots are `T3_ACTION_FINITE_IFF_BEFORE`,
`T3_ACTION_TOP_IFF_AT_OR_AFTER`, `T3_X_EQ_REGULAR`, and
`T3_QFB_ACTION_IFF_REGULAR`.

These identities do not prove that the action is finite for every datum.

---

## 7. QFA bottom-up closure

```mermaid
flowchart TD
  C01{{calibrated graph density}}
  C03{{moving tests}}
  C04{{work convergence}}
  C05{{kinetic/cross/polarization}}
  R01{{restart cover}}
  R02{{energy equality and future uniqueness}}
  S03{{local smooth readout}}
  S04{{smooth gluing}}
  U05{{weak existence}}
  QFA[Physical QFA3]
  DOM{{two obstruction transfers}}
  EQD[R3 NSE_A iff T3 NSE_B]

  C01 --> QFA
  C03 --> QFA
  C04 --> QFA
  C05 --> QFA
  R01 --> QFA
  R02 --> QFA
  S03 --> QFA
  S04 --> QFA
  U05 --> QFA

  DOM --> EQD

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef target fill:#ffebee,stroke:#c62828;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  class C01,C03,C04,C05,R01,R02,S03,S04,U05,DOM open;
  class QFA target;
  class EQD theorem;
```

The closure theorems make every analytical comparison and continuation premise
visible. The domain equivalence is derived from two directed obstruction
transfers.

---

## 8. Infinitesimal-QF, bounded core, and transfer extinction

```mermaid
flowchart TD
  QFP{{QF time provider}}
  GERM[certified from every positive onset]
  STRONG[strong for every positive time]
  ACT[action finite on every horizon]
  CORE[finite action on bounded low-name core]
  BOOL[FRONTKNOB totality]
  SURV[survival at each horizon]
  AMP[finite amplification]
  EXT[finite-depth transfer extinction]
  FULL[universal pointwise regularity]

  QFP --> GERM
  GERM <--> STRONG
  STRONG <--> ACT
  ACT <--> CORE
  CORE <--> BOOL
  ACT <--> SURV
  SURV <--> AMP
  AMP <--> EXT
  EXT <--> FULL

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class QFP open;
  class GERM,STRONG,ACT,CORE,BOOL,SURV,AMP,EXT theorem;
  class FULL target;
```

Every equivalence is relative to explicit coding, continuation, sector recovery,
calibration, or PDE identification interfaces. A Bool-valued certificate search
is not automatically a recursive implementation.

---

## 9. QUANTUM_EXCLUSION and MMSM

```mermaid
flowchart TD
  LAW{{fixed Gaussian law}}
  MODEL{{selected GGH model and measurability}}
  NATIVE{{NativeSpine}}
  IDENT{{action-domain identification}}
  ZERO{{ZeroDefect}}
  GAP{{null regular-to-selected gap}}
  CERT[certificate mass exhaustion]
  OBS[finite-observation vanishing]
  QF[infinitesimal-QF full mass]
  QE[QUANTUM_EXCLUSION identity]
  COVER[CoverageRoute]
  CELL[FrontierAt]
  MMSM[MMSM all cells]

  CERT --> ZERO
  OBS --> ZERO
  QF --> ZERO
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
  class CERT,OBS,QF,QE,COVER,CELL theorem;
  class MMSM target;
```

Under native soundness, measurability, and action-domain identification:

```text
FrontierAt
  ↔ ZeroDefect AND null regular-to-selected gap.
```

The identity does not supply either nullity.

---

## 10. Least-factor GP and prime-root chains

```mermaid
flowchart TD
  N[integer N]
  GP[divisor-hit GP diagonal]
  FIRST[first nonzero coordinate]
  MF[Nat.minFac N]
  STEP[primeStep p]
  ROOT[root prime]
  DEPTH[iteration depth]
  ODD[odd prime]
  SIEVE{{nonroot sieve bound}}
  DENS[root density one]

  N --> GP
  GP --> FIRST
  FIRST <--> MF
  MF --> STEP
  ROOT --> ODD
  DEPTH --> ODD
  ODD --> ROOT
  ODD --> DEPTH
  SIEVE --> DENS

  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef target fill:#ffebee,stroke:#c62828;
  class GP,FIRST,MF,STEP,ROOT,DEPTH,ODD theorem;
  class SIEVE open;
  class DENS target;
```

`MINFAC_EQ_IFF_GP_FIRST_HIT` is an exact encoding, not an algorithmic speedup.
`fromRootDepth_bijective` gives unique root/depth decomposition. Density one
still requires the explicit nonroot counting bound.

---

## 11. Collatz first-return certificate hierarchy

```mermaid
flowchart TD
  DIV{{unbounded-orbit capture<br/>20 mod 27}}
  CYC{{nontrivial-cycle capture<br/>20 mod 27}}
  WF{{well-founded first-return relation}}
  MEAS{{measure into a well-founded relation}}
  LEX{{lexicographic phase/depth measure}}
  FIN{{finite residue certificate + coverage}}
  AFF{{finite affine certificate + coverage}}
  COLLATZ[shortcut Collatz conjecture]

  DIV --> COLLATZ
  CYC --> COLLATZ
  WF --> COLLATZ
  MEAS --> COLLATZ
  LEX --> COLLATZ
  FIN --> COLLATZ
  AFF --> COLLATZ

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef target fill:#ffebee,stroke:#c62828;
  class DIV,CYC,WF,MEAS,LEX,FIN,AFF open;
  class COLLATZ target;
```

The finite checker verifies a supplied table. The substantive theorem must also
show every actual first return is represented by a listed edge.

---

## 12. Odd-zeta rational Gram and score chain

```mermaid
flowchart LR
  U{{uniform odd-zeta admission}}
  GAP[adjacent rational root gap delta]
  INT[integer certificate B Delta < q0]
  GRAM[rational positive Gram minimum gamma]
  SCORE[GGH packet score sigma]
  SAT[score supremum = 1]
  IRR[odd-zeta irrationality receiver]

  GAP <--> INT
  GAP <--> GRAM
  GRAM <--> SCORE
  SCORE <--> SAT
  U <--> INT
  U --> IRR

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class U open;
  class GAP,INT,GRAM,SCORE,SAT theorem;
  class IRR target;
```

The finite arithmetic/Gram/score identities are exact B-Tier reductions. The
uniform all-budget admission remains the conjectural input. The packet score is
not a native NSE GGH identification.

---

## 13. Yang–Mills GP conductance route

```mermaid
flowchart TD
  NSEAX[[AX_NSE_B_T3_OBSTRUCTION]]
  DAT[obstructed datum]
  FW{{Fourierman divergence}}
  YM{{physical YM Markov realization}}
  OBS{{actual GP observable identification}}
  DEF{{cofinal normalized joint defect}}
  COND[arbitrarily small conductance]
  GAP[MassGapObstruction for supplied realization]

  NSEAX --> DAT
  DAT --> FW
  YM --> COND
  OBS --> DEF
  FW --> DEF
  DEF --> COND
  COND --> GAP

  classDef ax fill:#f3e5f5,stroke:#6a1b9a;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class NSEAX ax;
  class FW,YM,OBS,DEF open;
  class DAT,COND theorem;
  class GAP target;
```

The conclusion is scoped to the supplied correctly identified realization. It
does not rule out every admissible gapped continuum Yang–Mills theory.

---

## 14. Native GGH finite-Gram route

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

Universal pointwise GGH admission is stronger than measure-one MMSM. The reverse
arrow is unavailable.

---

## 15. Evidence graph

```mermaid
flowchart LR
  SOURCE[prepared source]
  SUB[submitted request]
  RUN[request-bound native work pass]
  CERT[final certification]
  DB[database admission]
  PUB[authorized publication]

  SOURCE --> SUB --> RUN --> CERT --> DB --> PUB
```

No reverse arrow is permitted. In particular:

```text
SUBMITTED with no terminal observation = UNKNOWN
source publication != native work pass
compiler exit zero != final certification
final certification != database admission
database admission != publication for another theorem or commit.
```

Historical receipts remain attached to their exact source revisions and targets.