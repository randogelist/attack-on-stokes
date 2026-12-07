# Current dependency graph — MasterPackage V16 and analytic `minFac`

**Branch:** `main`  
**Classification:** `CURRENT_STATIC_DEPENDENCY_VISUALIZATION`  
**Evidence status:** visualization only. Open/provider nodes remain premises.
The V16 native request is `SUBMITTED / UNKNOWN`.

This file supersedes the MasterPackage portion of
[`CURRENT_DEPENDENCY_GRAPH_V13.md`](CURRENT_DEPENDENCY_GRAPH_V13.md). The V13
file remains the historical sampling-stage predecessor.

---

## 1. MasterPackage V16

```mermaid
flowchart TD
  NC[native Cayley identity package]
  AX[Native-Cayley MinimalAXInputs]

  S6{{six concrete AHVR sectors}}
  AHGP{{AHVR iff canonical GP<br/>sectorwise}}

  M[one Hausdorff moment tower]
  GP[canonical GP trace moments]
  HVR[HVR moments]
  BKQR[derived BKQR towers]

  SAMP{{exact marked-coordinate sampling}}
  HTB[Herglotz -> BKQR]

  FIN{{finite BKQR representation<br/>for every truncation}}
  UT{{uniform full-profile tails<br/>in cutoff variable}}
  TT{{target truncations converge}}
  BTH[BKQR -> Herglotz]
  IFF[BKQR iff Herglotz]

  MASTER[minimal five-formulation<br/>MASTER_PACKAGE]
  URH[Universal RH]
  SHARP[sharp AHVRPNT]
  DICK[Dickson]
  HL[Hardy-Littlewood]
  TPC[Twin Primes]
  GOLD[Strong Goldbach]

  NC --> AX
  AX --> S6

  M --> GP
  M --> HVR
  M --> BKQR
  GP --> HVR
  HVR --> BKQR

  SAMP --> HTB
  FIN --> BTH
  UT --> BTH
  TT --> BTH
  SAMP --> IFF
  BTH --> IFF
  HTB --> IFF

  S6 --> MASTER
  AHGP --> MASTER
  GP --> MASTER
  HVR --> MASTER
  BKQR --> MASTER
  IFF --> MASTER

  MASTER --> URH
  MASTER --> SHARP
  MASTER --> DICK
  MASTER --> HL
  MASTER --> TPC
  MASTER --> GOLD

  PP[[principal AHVRPNT endpoint]]
  HBR[[HVR Bernstein endpoint]]
  PP -. optional one-point discharge .-> S6
  HBR -. optional twin discharge .-> S6

  classDef constructed fill:#e8f5e9,stroke:#2e7d32;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef target fill:#ffebee,stroke:#c62828;
  classDef historical fill:#f3e5f5,stroke:#6a1b9a;

  class NC,AX,M,GP,HVR,BKQR,HTB,BTH,IFF,MASTER constructed;
  class S6,AHGP,SAMP,FIN,UT,TT open;
  class URH,SHARP,DICK,HL,TPC,GOLD target;
  class PP,HBR historical;
```

### Exact reading

```text
source-constructed fixed carrier:
  native Cayley package;

canonical middle coordinate:
  one Hausdorff tower gives GP, HVR, and derived BKQR;

remaining open sector/logical input:
  six sectors;
  AHVR iff canonical GP;

remaining exact-construction input:
  BKQR/Herglotz marked sampling;

remaining infinite-passage input:
  finite representations for every truncation;
  profile approximation uniform in cutoff;
  target-truncation convergence.
```

The full `BKQRToHerglotzReconstruction` field has disappeared. Its content is
now decomposed into finite representations and two explicit convergence
requirements.

---

## 2. Truncation theorem

```mermaid
flowchart LR
  FP[full profile at cutoff r]
  AP[Nth finite profile at cutoff r]
  AT[Nth target profile]
  FT[full target profile]

  FP -->|uniform in r| AP
  AP -->|r -> infinity| AT
  AT -->|N -> infinity| FT

  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  class FP,AP,AT,FT theorem;
```

For a requested error `epsilon`, choose one truncation large enough for both
profile and target errors, then choose a cutoff large enough for the fixed
truncation. The three errors are bounded by `epsilon/3`.

This is the theoremic diagonal passage:

```lean
HerglotzTruncationData.tendsto_profile_of_truncations.
```

---

## 3. Removed MasterPackage dependencies

```mermaid
flowchart TD
  OLD[historical broad frontier]
  BATCH[ten-field AX batch]
  CAX[selected structural Cayley AX]
  GPH[external GP/HVR identification]
  HB[opaque Herglotz -> BKQR]
  BH[opaque BKQR -> Herglotz]

  NEW[current V16 frontier]
  NC[native Cayley]
  CM[canonical moment tower]
  SAMP[exact sampling]
  TRUNC[controlled truncations]

  OLD --> BATCH
  OLD --> CAX
  OLD --> GPH
  OLD --> HB
  OLD --> BH

  NC --> NEW
  CM --> NEW
  SAMP --> NEW
  TRUNC --> NEW

  classDef removed fill:#eceff1,stroke:#616161,stroke-dasharray: 5 5;
  classDef current fill:#e8f5e9,stroke:#2e7d32;
  class OLD,BATCH,CAX,GPH,HB,BH removed;
  class NEW,NC,CM,SAMP,TRUNC current;
```

“Removed” means absent from the current theorem type or replaced by a
source-constructed object. It does not erase the independent mathematical value
of those packages elsewhere.

---

## 4. Universal analytic `minFac` package

```mermaid
flowchart TD
  N[integer N > 1]
  DS[finite nontrivial-divisor spectrum]
  GS[unique ground state = minFac N]

  FV[exponential feature vector]
  K[divisor kernel K_N]
  GRAM[finite evaluation matrices are Gram]
  PSD[covariance kernel]

  V[variance / partition function]
  NV[normalized variance -> 1]
  FE[free energy -> minFac N]
  SM[first spectral moment]
  GM[Gibbs mean -> minFac N]
  LD[logarithmic slope = Gibbs mean]
  FULL[full analytic minFac encoding]

  N --> DS
  DS --> GS
  DS --> FV
  FV --> K
  K --> GRAM
  GRAM --> PSD
  K --> V
  GS --> NV
  V --> NV
  NV --> FE
  DS --> SM
  V --> GM
  SM --> GM
  V --> LD
  GM --> LD

  GS --> FULL
  PSD --> FULL
  NV --> FULL
  FE --> FULL
  GM --> FULL
  LD --> FULL

  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  class N,DS,GS,FV,K,GRAM,PSD,V,NV,FE,SM,GM,LD,FULL theorem;
```

The exact identities are universal in `N`; they contain no selected Mersenne or
record-prime hypothesis. They are analytical encodings, not complexity
reductions.

---

## 5. Discrete and analytic `minFac` encodings

```mermaid
flowchart LR
  MF[Nat.minFac N]
  FH[first active divisor coordinate]
  GS[divisor-spectrum ground state]
  FE[free-energy limit]
  GM[Gibbs-mean limit]
  LS[logarithmic-slope limit]

  MF <--> FH
  MF <--> GS
  GS --> FE
  GS --> GM
  GM <--> LS

  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  class MF,FH,GS,FE,GM,LS theorem;
```

The first-hit identity is discrete and exact. The thermodynamic identities are
asymptotic consequences of the same finite divisor spectrum.

---

## 6. Evidence graph

```mermaid
flowchart LR
  SOURCE[prepared source]
  SUB[immutable request submitted]
  WORK[request-bound native work pass]
  CERT[final certification]
  DB[database admission]
  PUB[authorized publication]

  SOURCE --> SUB --> WORK --> CERT --> DB --> PUB
```

Current relevant states:

```text
MasterPackage V16: SUBMITTED / UNKNOWN;
analytic minFac package: prepared source, no assigned native worker.
```

No reverse inference is valid.
