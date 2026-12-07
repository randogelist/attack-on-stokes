# Current dependency graph — MasterPackage V13 and GGH terminal architecture

**Branch:** `main`  
**Classification:** `CURRENT_STATIC_DEPENDENCY_VISUALIZATION`  
**Evidence status:** diagrammatic source index only. Dashed, `AX`, `provider`,
`frontier`, and `open` arrows remain explicit assumptions or construction tasks.

This file supersedes the MasterPackage section of
[`DEPENDENCY_GRAPH.md`](DEPENDENCY_GRAPH.md). The older file remains useful for
its RH/Grand, PLSI, arithmetic, computation, Yang–Mills, MMSM, and evidence
sections.

---

## 1. MasterPackage V13

```mermaid
flowchart TD
  CS[[registered structural Cayley endpoint]]
  AX[MinimalAXInputs]

  Z{{zero-line sector}}
  O{{one-point sector}}
  A{{affine-correlation sector}}
  AT{{affine-tail sector}}
  T{{twin-pair sector}}
  G{{Goldbach-reflection sector}}

  AHGP{{AHVR iff GP<br/>each sector}}
  GPHVR{{exact GP/HVR<br/>coordinate identification}}
  SAMP{{exact BKQR/Herglotz<br/>marked-coordinate sampling}}
  RECON{{one-way BKQR -> Herglotz<br/>analytic reconstruction}}

  GPH[GP iff HVR]
  HB[HVR iff derived BKQR]
  BKH[Herglotz -> BKQR]
  IFF[BKQR iff Herglotz]

  MASTER[minimal five-formulation<br/>MASTER_PACKAGE]
  URH[Universal RH]
  SHARP[sharp AHVRPNT]
  DICK[Dickson]
  HL[Hardy-Littlewood]
  TPC[Twin Primes]
  GOLD[Strong Goldbach]

  CS --> AX
  AX --> Z

  Z --> MASTER
  O --> MASTER
  A --> MASTER
  AT --> MASTER
  T --> MASTER
  G --> MASTER
  AHGP --> MASTER

  GPHVR --> GPH
  GPH --> MASTER
  HB --> MASTER

  SAMP --> BKH
  SAMP --> IFF
  RECON --> IFF
  IFF --> MASTER

  MASTER --> URH
  MASTER --> SHARP
  MASTER --> DICK
  MASTER --> HL
  MASTER --> TPC
  MASTER --> GOLD

  PP[[principal AHVRPNT endpoint]]
  HBR[[HVR Bernstein endpoint]]
  PP -. optional one-point discharge .-> O
  HBR -. optional twin discharge .-> T

  classDef ax fill:#f3e5f5,stroke:#6a1b9a;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class CS,PP,HBR,AX ax;
  class Z,O,A,AT,T,G,AHGP,GPHVR,SAMP,RECON open;
  class GPH,HB,BKH,IFF,MASTER theorem;
  class URH,SHARP,DICK,HL,TPC,GOLD target;
```

### Exact interpretation

```text
fixed registered AX object:
  structural Cayley only;

open sector frontier:
  six concrete sector propositions;

open coordinate constructions:
  GP/HVR identification;
  BKQR/Herglotz marked sampling;

open logical/analytic ribs:
  AHVR iff GP;
  BKQR -> Herglotz;

theoremic ribs:
  GP iff HVR after coordinate identification;
  HVR iff derived BKQR;
  Herglotz -> BKQR after sampling;
  full BKQR iff Herglotz after sampling and reconstruction.
```

Principal AHVRPNT and HVR Bernstein are optional ways to prove two sector
fields. They are not dependencies of the generic V13 capstone.

---

## 2. GGH represented-domain and universal-admission distinction

```mermaid
flowchart TD
  S[smooth data S]
  D[admitted smooth domain D_T]
  W[admitted smooth-readout witnesses]
  Q[quotient Qrep_T]
  PI[quotient readout pi-bar]
  P[fallback retraction P_T]
  GAMMA[total surjection Gamma_T]
  C[GGH_C: D_T = S]

  W --> Q
  Q --> PI
  PI <--> D
  S --> P
  P --> D
  P --> GAMMA
  GAMMA --> Q

  D --> C

  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef target fill:#ffebee,stroke:#c62828;
  class S,D,W,Q,PI,P,GAMMA theorem;
  class C target;
```

The exact identities are:

```text
Qrep_T ≃ D_T;
pi-bar o Gamma_T = P_T;
pi-bar(Gamma_T(a)) = a iff a belongs to D_T.
```

The fallback map is total and surjective onto the represented quotient, but it
is exact at the original datum only on the admitted domain. It does not prove
`D_T=S`.

---

## 3. GGH density and accessible frontier

```mermaid
flowchart TD
  XS[smooth reference paths]
  X[ambient graph Hilbert space]
  ES[smooth heat core]
  EH[closed heat subspace]
  GS[smooth tangent fibre]
  GH[closed Hilbert tangent fibre]
  DS[smooth admitted data]
  DC[admitted critical domain]
  OPEN{{finite-horizon openness}}
  F[accessible radial frontier F_acc]
  V[finite-dimensional section V]
  NULL[Leb_V(V intersect F_acc)=0]

  XS --> X
  ES --> EH
  GS --> GH
  DS --> DC
  OPEN --> F
  F --> V
  V --> NULL

  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  class XS,X,ES,EH,GS,GH,DS,DC,F,V,NULL theorem;
  class OPEN open;
```

The three density statements are ambient reference-path density, smooth tangent
density, and relative smooth density inside the admitted manifold. None proves
ambient density of admission in all smooth data.

The nullity theorem concerns accessible radial endpoints in finite-dimensional
sections. It does not assert that the entire nonadmitted set is null.

---

## 4. Quantitative action and flat admission gauge

```mermaid
flowchart TD
  Z[critical action Z_T]
  R[response inverse R_u]
  MISS{{actual missing datum}}
  DIST[distance to missing datum]
  LOW[logarithmic action lower bound]
  ZBAR[extended action Zbar_T]
  D[admitted domain = finite locus]
  LIP[Lipschitz admission gauge]
  FLAT[globally smooth flat gauge chi_T]

  Z --> R
  MISS --> DIST
  R --> LOW
  DIST --> LOW
  Z --> ZBAR
  ZBAR --> D
  ZBAR --> LIP
  ZBAR --> FLAT

  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  class MISS open;
  class Z,R,DIST,LOW,ZBAR,D,LIP,FLAT theorem;
```

These are B-Tier quantitative construction candidates. The lower bound is
conditional on an actual missing datum. The flat gauge is not an algorithm for
deciding whether a datum is admitted.

---

## 5. Constructive/obstructive duality

```mermaid
flowchart LR
  SMALL{{small-data admission}}
  OPEN{{open admitted domain}}
  MISS[one missing nonzero datum]
  FIRST[first accessible radial endpoint]
  C[GGH_C: universal exact coverage]
  O[GGH_O: actual accessible obstruction]
  NOTO[not GGH_O]
  NOTC[not GGH_C]

  SMALL --> FIRST
  OPEN --> FIRST
  MISS --> FIRST
  FIRST --> O

  C --> NOTO
  NOTO --> C
  O --> NOTC
  NOTC --> O

  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  classDef target fill:#ffebee,stroke:#c62828;
  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  class SMALL,OPEN,MISS open;
  class FIRST,C,O target;
  class NOTO,NOTC theorem;
```

The logical identity is:

```text
GGH_C iff not GGH_O,
```

and equivalently `GGH_O iff not GGH_C`, under the displayed openness and
small-data hypotheses. The identity chooses no branch.

---

## 6. Ehrenfest/Osgood necessity at an actual endpoint

```mermaid
flowchart TD
  RAY[admitted logarithmic datum ray]
  RESP[response identity]
  PSI[normalized trajectory psi]
  GEN[skew-adjoint generator Acal]
  COMM[observable commutator/covariance identity]
  W[positive Fourier observable q_W]
  ESC[graph norm escape iff q_W -> 0]
  OSG[Osgood primitive]
  FLUX[oriented normalized flux diverges]
  END{{actual finite accessible endpoint}}

  RAY --> RESP
  RESP --> PSI
  PSI --> GEN
  GEN --> COMM
  COMM --> W
  END --> ESC
  W --> ESC
  ESC --> OSG
  OSG --> FLUX

  classDef theorem fill:#e8f5e9,stroke:#2e7d32;
  classDef open fill:#fff3e0,stroke:#ef6c00,stroke-dasharray: 5 5;
  class RAY,RESP,PSI,GEN,COMM,W,ESC,OSG,FLUX theorem;
  class END open;
```

The exact generator and expectation identities are theoremic under the native
chart/response interfaces. Flux divergence is a necessary consequence of an
actual endpoint. It is not evidence that an endpoint exists and is not a
physical quantum interpretation of NSE.

---

## 7. Evidence boundary

```mermaid
flowchart LR
  SOURCE[prepared source / B-Tier derivation]
  SUB[immutable request submitted]
  RUN[request-bound native work pass]
  CERT[final certification]
  DB[database admission]
  PUB[authorized publication]

  SOURCE --> SUB --> RUN --> CERT --> DB --> PUB
```

No reverse inference is valid. In particular:

```text
source-only V13 or M6/EH documentation != native work pass;
SUBMITTED without terminal observation = UNKNOWN;
historical GGH support != current DU/EH or M6 action certification.
```
