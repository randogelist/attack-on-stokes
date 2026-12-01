# Attack on Stokes

### GGH regular representation of Navier–Stokes

**B-Tier theorem architecture · Unforced common tree + two open conjectures · Separate forced extension**

$$
\boxed{C^\infty_{\sigma,0}
  \xrightarrow{\ \Gamma\ }
  \mathrm{GGH}_{\mathrm{rep}}^\infty
  \xrightarrow{\ \bar\pi\ }
  \mathrm{REGULAR}}
$$

[Project goal](PROJECT_GOAL.txt) · [Unforced theorem register](endpoints/MAIN_FRONTIER.txt) · [Forced theorem register](endpoints/FORCED_FRONTIER.txt) · [Proof evidence](#formalization-and-netcup-evidence)

The objective is a Hilbert-geometric representation of ordinary Navier–Stokes regularity, with a faithful smooth readout on the admitted domain. The common theorem tree does not assume global smooth-data regularity. Universal exact-data admission and its complementary Ehrenfest obstruction are open.

## The Main theorem tree

```mermaid
flowchart TD
    subgraph U["I · UNFORCED — GGH_MAIN (M1–M6)"]
        direction TB
        C["Smooth solenoidal data"]
        R["M1 · Surjective representation"]
        F["M2 · Smooth readout fidelity"]
        S["M3 · Ordinary NSE regularity"]
        H["M4 · Global Hilbert structure"]
        L["M5 · Local Fréchet–Lie structure"]
        D["M6 · Density and null accessible frontier"]
        C --> R --> F --> S
        H --- R
        H --- S
        H --> L --> D
        F --- D
    end
    U --> DU["DU / EH · Shared terminal-branch support"]
    DU --> C7["M7 · GGH_C<br/>Constructive conjecture · OPEN"]
    DU --> O8["M8 · GGH_O<br/>Ehrenfest obstruction · OPEN"]
    C7 <-. complementary under native calibration .-> O8
    subgraph V["II · FORCED — separate package"]
        direction TB
        FS["M9 · FDSN all-dimensional extension"]
        FC["M10 · Analytical critical compensation"]
    end
    subgraph OPT["III · OPTIONAL"]
        FK["M11 · FK critical threshold link"]
    end
    FC -.- FK
    classDef conjecture fill:#fff3cd,stroke:#b7791f,color:#663c00
    classDef optional fill:#eef2ff,stroke:#6366f1,color:#312e81,stroke-dasharray: 4 3
    class C7,O8 conjecture
    class FK optional
```

The diagram groups the public statements; it is not the Lean import order. The forced and optional packages are independent of the two unforced conjectural outcomes. M11 is a structural comparison, not a dependency of M1–M10.

---

## I. Unforced Navier–Stokes

### Native setting

Fix viscosity $\nu>0$, finite physical horizon $T>0$, dimension $n\ge2$ and domain $\Omega=\mathbb T^n$ or $\mathbb R^n$. Use mean-zero smooth solenoidal data on the torus and the compatible smooth finite-energy Sobolev core on Euclidean space. Denote the smooth core by $S$, the calibrated critical data Hilbert space by $H_c$, and the Stokes trajectory Hilbert space by $X_T$.

$$
\begin{gathered}
S=C^\infty_{\sigma,0}(\mathbb T^n)
\quad\text{(periodic case)},\\
F(u)=u-Q(u,u),\qquad F(u)=Ea,\\
D_T^c=\{a\in H_c:\text{ordinary NSE regular through }T\},
\qquad D_T=D_T^c\cap S.
\end{gathered}
$$

Here $E$ is the heat lift and $Q$ is the calibrated symmetric bilinear Duhamel product. Let $W_T^\infty$ be the admitted representatives with smooth readout. Two representatives are identified exactly when they have the same initial readout:

$$
w\sim w' \iff \pi(w)=\pi(w'),\qquad
\mathrm{GGH}_{\mathrm{rep},T}^{\infty}=W_T^\infty/{\sim}.
$$

Distinguish the smooth-readout quotient from the ambient Hilbert space $\mathrm{GGH}_{H,T}=X_T$. The nonlinear solution manifold need not itself be a Hilbert vector space. The native constructions below are theorem targets under the specified analytic calibration; the common tree is not yet a completed native formal proof.

### M1 — Surjective representation

**GGH_SURJECTIVE_REPRESENTATION**

With representation soundness and completeness on the already regular domain, the induced readout identifies the quotient with $D_T$. A total surjection can be constructed by a regularity retraction $P_T:S\to D_T$ fixing $D_T$ and sending other inputs to a fixed regular seed (e.g. zero).

$$
\boxed{\Gamma_T=\bar\pi^{-1}\circ P_T:
S\twoheadrightarrow\mathrm{GGH}_{\mathrm{rep},T}^{\infty}}
$$

```mermaid
flowchart LR
    S["Smooth data S"] -->|"retraction P_T"| D["Admitted smooth data D_T"]
    D <-->|"bijective readout"| G["GGH smooth quotient"]
    S ==>|"surjection Γ_T"| G
```

This construction is set-theoretic, not an algorithm for deciding admission, not a continuous global selection, and not a surjection onto all rough vectors of $X_T$.

### M2 — Smooth readout fidelity

**GGH_SMOOTH_READOUT_FIDELITY**

$$
\boxed{
\bar\pi:\mathrm{GGH}_{\mathrm{rep},T}^{\infty}
\hookrightarrow S,\qquad
\operatorname{im}\bar\pi=D_T
}
$$

$$
\bar\pi\circ\Gamma_T=P_T,\qquad
\bar\pi(\Gamma_T(a))=a\ \Longleftrightarrow\ a\in D_T.
$$

On the admitted domain, the forward and reverse maps are mutually inverse. The raw witness readout can remain many-to-one; the trace of an arbitrary Hilbert trajectory need not be smooth.

### M3 — Ordinary NSE regularity readout

**GGH_REGULARITY_READOUT**

For a smooth reference $v$, let $b=\operatorname{tr}v$ and $a=b+\xi$. Use the actual linearized response $L_v$ and a calibrated bounded inverse (or the right inverse required by the soundness construction) $R_v$:

$$
\begin{aligned}
L_v h &= h-Q(v,h)-Q(h,v),\\
\|R_v Q(h,k)\|_{X_T}&\le\beta_v\|h\|_{X_T}\|k\|_{X_T},\\
\gamma_T(a;v)&=4\beta_v\|R_v(Ea-F(v))\|_{X_T}.
\end{aligned}
$$

$$
\boxed{\gamma_T(a;v)<1
\quad\Longrightarrow\quad
\exists u\in X_T:\ F(u)=Ea}
$$

After native calibration, the graph hit is an ordinary unforced NSE solution with the exact initial trace. Thus every admitted representative certifies regularity through $T$. Conversely, representation completeness requires approximate smooth references near already regular solutions and stability of their inverse responses. Together these give the readout equality $\bar\pi(\mathrm{GGH}_{\mathrm{rep},T}^{\infty})=D_T$.

Global readout requires compatible finite-horizon solutions, or an independently certified matching tail. A finite-horizon certificate is not a global regularity proof.

### M4 — Global Hilbert structure

**GGH_GLOBAL_HILBERT**

Realize the complete Stokes graph space in native trace and force coordinates. Write $Y_T$ for the calibrated Hilbert space of forcing coordinates and $A=-\mathbb P\Delta$ for the Stokes operator.

$$
\boxed{
\mathrm{GGH}_{H,T}=X_T
\ \cong_{\mathrm{isom.}}\
H_c\oplus Y_T
}
$$

The native Stokes coordinate map is

$$
u\longmapsto
(\operatorname{tr}u,\partial_tu+\nu Au).
$$

The heat lift $E$ is isometric with closed image, and $\operatorname{tr}E=I$. Finite orthogonal time cuts, causal propagation and local diagonal smallness are the route to $R_u=L_u^{-1}$ for every native $u\in X_T$. Uniform response bounds on bounded graph balls and exact midpoint identities support bounded-layer continuation.

```mermaid
flowchart LR
    A["Initial trace + Stokes forcing"] <-->|"isometry"| H["Complete X_T"]
    H --> K["Finite orthogonal time cuts"]
    K --> L["Diagonal smallness + causal advance"]
    L --> R["Bounded linearized inverse R_u"]
    R --> P["Native response charts"]
```

**Current native batch:** WR05C — Stokes primitives, Hilbert completion and native trace. Finite real spectral and causal-cut components already have recorded work-pass evidence; infinite-dimensional native realization remains open.

### M5 — Local Fréchet–Lie structure

**GGH_LOCAL_FRECHET_LIE**

The smooth solenoidal core $S$ has its compatible Sobolev projective-limit topology and the vector-field Lie bracket. At a regular datum $a$, use the compatible smooth solution chart $U_T$ and its differential $J_a=DU_T(a)=R_{u_a}E$ with $\operatorname{tr}J_a=I$.

$$
\begin{aligned}
[h,k]&=(h\cdot\nabla)k-(k\cdot\nabla)h,\\
\mathfrak g_a&=J_a(S),\\
\boxed{[J_a h,J_a k]_a=J_a[h,k]}&,\qquad
g_a(h,k)=\langle J_a h,J_a k\rangle_{X_T}.
\end{aligned}
$$

The bracket and Fréchet topology are transported to the smooth tangent fibre. The metric is a positive weak Hilbert metric. The claim is local and tangent-fibre based: it does not make the entire nonlinear regularity domain a Lie algebra or extend the bracket continuously to the full critical Hilbert completion without further estimates.

### M6 — Smooth–Hilbert density and null accessible frontier

**GGH_SMOOTH_HILBERT_DENSITY**

The compatible density statements are

$$
\boxed{
\begin{aligned}
\overline{X_T^\infty}^{\,X_T}&=X_T,\\
\overline{E(S)}^{\,X_T}&=E(H_c),\\
\overline{\mathfrak g_a}^{\,X_T}&=J_a(H_c),\\
\overline{D_T^c\cap S}^{\,D_T^c}&=D_T^c.
\end{aligned}}
$$

The first is smooth reference-path density; the second is heat-subspace density; the third is smooth tangent density in its closed Hilbert fibre; the fourth is relative density within the open admitted critical domain.

**M6.4–M6.7 — Independent accessible-frontier measure theorem.** For a smooth unit direction $\theta$ define

$$
U_\theta=\{\tau\in\mathbb R:e^\tau\theta\in D_T\},
\qquad
F_\theta=\{\text{finite endpoints of components of }U_\theta\}.
$$

```mermaid
flowchart LR
    A["Small-data interval"] --- B(("Endpoint"))
    B -.- C["Nonadmitted amplitudes"]
    C -.- D(("Endpoint"))
    D --- E["Another admitted interval"]
```

Schematic ray only: it does not assert that any finite endpoint exists. If $D_T$ is open, each $F_\theta$ is countable. Rational anchors, Borel endpoint graphs and log-polar integration then give

$$
\boxed{
\forall V\subset S,\ 0<\dim V<\infty:\qquad
\operatorname{Leb}_V(V\cap F_{\mathrm{acc}})=0
}
$$

where $V$ is a linear section and $F_{\mathrm{acc}}=\{e^\tau\theta:\tau\in F_\theta\}$. With calibrated bounded-layer continuation, an actual accessible endpoint additionally forces graph-norm escape.

The measure theorem is independent of the coverage conjectures. It does **not** show density of regular data in all of $S$, or nullity of the entire nonadmitted remainder. Its abstract proof route is mathematically A-Tierable in intent; exact formal interfaces are pending.

---

### The two terminal conjectures

DU (constructive–obstructive duality) and EH (Ehrenfest obstruction necessity) are shared theorem support, independent of the common M1–M6 tree. In a calibrated context with open admission and a small-data core,

$$
D_T=S\quad\Longleftrightarrow\quad F_{\mathrm{acc}}=\varnothing.
$$

Across all required contexts and horizons:

$$
\boxed{\mathrm{GGH_C}\quad\Longleftrightarrow\quad
\neg\mathrm{GGH_O}}
$$

Neither branch has been proved.

#### M7 — GGH_C: constructive exact-data admission (OPEN)

$$
\boxed{\forall a\in S,\quad\bar\pi(\Gamma_T(a))=a}
$$

Equivalently, every smooth initial datum is admitted exactly, not merely mapped to a fallback regular representative. Quantify all required contexts and horizons. The preferred differential route is AB63 (**GGH_PRIME_OSGOOD_CONDITION**), with conditional closure AB64.

Along an existing admitted ray $a_\tau=e^\tau\theta$, let $\psi=u/\|u\|_{X_T}$ and $G=R_uQ(u,-)$. For the real Hilbert inner product set

$$
S_G=\tfrac12(G+G^*),\qquad A_G=\tfrac12(G-G^*),\qquad
\mathcal A=A_G+[S_G,P_\psi].
$$

Then $\mathcal A^*=-\mathcal A$, $\psi'=\mathcal A\psi$. With the positive Fourier observable $W$ from AB59, $q_W=\langle\psi,W\psi\rangle$ and the fixed Osgood weight $\phi$ satisfying $\int_0^1 ds/\phi(s)=\infty$,

$$
\frac{d}{d\tau}q_W=\langle\psi,[W,\mathcal A]\psi\rangle.
$$

The proposed bound is

$$
\boxed{
\frac{[-\langle\psi_a,[W,\mathcal A_a]\psi_a\rangle]_+}
{\phi(q_W(a))}\le K(a)
}
$$

on already admitted nonzero smooth data, for a majorant $K$ locally bounded on the entire nonzero ambient smooth space, including potential nonadmitted points. This is the open estimate, not a proved uniform bound.

#### M8 — GGH_O: Ehrenfest obstruction (OPEN)

There exists an actual accessible radial endpoint in at least one required calibrated context:

$$
\boxed{F_{\mathrm{acc}}\ne\varnothing.}
$$

At any such finite endpoint, orient $\tau$ toward the endpoint $\tau_*$, reversing the generator sign for a left endpoint. EH gives the necessary behavior

$$
\begin{gathered}
\|u\|_{X_T}\longrightarrow\infty,\qquad q_W\longrightarrow0,\\
\boxed{
\lim_{b\uparrow\tau_*}
\int_{\tau_0}^{b}
\frac{-\langle\psi,[W,\mathcal A]\psi\rangle}{\phi(q_W)}\,d\tau
=+\infty .
}
\end{gathered}
$$

The displayed orientation parametrizes the approach from below; the positive-part charge also diverges. This is a necessary obstruction law under native calibration, not evidence that an obstruction actually exists. Failure to establish AB63 does not construct an obstruction. The parameter $\tau$ here is log-amplitude, not physical time.

The corresponding total regularity retraction satisfies the abstract equivalence

$$
P_T\ \text{injective}\quad\Longleftrightarrow\quad
D_T=S\quad\Longleftrightarrow\quad P_T=I_S.
$$

The native construction and global injectivity are open. Raw witness readout injectivity is not required.

**Globalization.** In the selected periodic 3D convention the QFB horizon is $T_Q(a,\nu)=\|a\|_2^4/(4\pi^2\nu^5)$. Use a fixed target horizon only with an independently established matching tail and overlap. Otherwise work on every finite horizon and glue by native uniqueness. No arbitrary-dimensional extrapolation of QFB is assumed.

---

## II. Forced Navier–Stokes

The forced package is separate from the unforced common tree and conjectures. Its exact graph action changes the force. Forced singularity is not an unforced counterexample.

### M9 — FDSN all-dimensional extension

**FDSN_ALL_DIMENSIONAL_EXTENSION**

For each finite $n\ge2$ and viscosity $\nu>0$, define the pressure-form graph residual

$$
\mathcal N(u,p,f)=\partial_tu-\nu\Delta u+(u\cdot\nabla)u+\nabla p-f.
$$

For smooth solenoidal $h$ with zero initial trace, set

$$
\begin{aligned}
u_h&=u+h,\qquad p_h=p,\\
f_h&=f+\partial_th-\nu\Delta h
 +(u\cdot\nabla)h+(h\cdot\nabla)u+(h\cdot\nabla)h.
\end{aligned}
$$

$$
\boxed{(u_h(0),\mathcal N(u_h,p_h,f_h))=
(u(0),\mathcal N(u,p,f))}
$$

The transformations satisfy $T_k\circ T_h=T_{h+k}$ and $T_h^{-1}=T_{-h}$; on compatible unrestricted pressure-fixed graph fibres they are free and transitive.

**Concrete regular witnesses.** Take a smooth time bump $\beta$ supported in $(0,s)$ and a nonconstant compact smooth spatial bump $\chi$ on $\mathbb R^n$.

| Domain | Velocity (zero initial datum, $p=0$) | Force |
| --- | --- | --- |
| $\mathbb T^n$, $n\ge2$ | $\beta(t)\sin(2\pi x_2)e_1$ | $(\beta'+4\pi^2\nu\beta)\sin(2\pi x_2)e_1$ |
| $\mathbb R^n$, $n\ge2$ | $\beta(t)(\partial_2\chi,-\partial_1\chi,0,\ldots,0)$ | $\partial_tu-\nu\Delta u+(u\cdot\nabla)u$ |

These are explicit smooth manufactured regular solutions, not singular witnesses.

**Source-dependent singular witnesses.** The pinned external 3D seed interface is [openai/NavierStokesAndEuler at f9e8bc5…](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd): [Euclidean theorem](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean), [periodic corollary](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean).

```mermaid
flowchart TD
    T["Pinned periodic 3D seed"] --> TN["T³ × Tⁿ⁻³ · n ≥ 3"]
    R["Pinned Euclidean 3D seed"] --> RT["R³ × Tᵐ · finite transverse volume"]
    R -.-> RN["Pure Rⁿ · n > 3<br/>TFRL_n OPEN"]
    TN --> P["Smooth prefix perturbation families"]
    RT --> P
    classDef open fill:#fff3cd,stroke:#b7791f,color:#663c00
    class RN open
```

The suspension is the exact identity

$$
u_n(t,x',y)=(u_3(t,x'),0,\ldots,0),\qquad
p_n=p_3,\qquad f_n=(f_3,0,\ldots,0).
$$

It preserves the equation and singular time $T_*=1$ within the pinned seed's hypotheses. Retain the Euclidean uniformly bounded kinetic-energy competitor qualification and the periodic smooth global competitor exclusion. Smooth solenoidal prefix perturbations supported before $s<1$ preserve the entire later tail and singular behavior.

The pure finite-energy Euclidean lift in $n>3$ remains open (TFRL_n); constant extension there has infinite energy and transverse cutoff creates additional residual terms. No 2D smooth-force singularity is asserted. The external seed declarations are source inputs, not independently audited upstream proofs in this repository.

### M10 — Forced analytical critical compensation

**FORCED_ANALYTICAL_CRITICAL_COMPENSATION**

On actual smooth forced NSE trajectories use the calibrated critical spaces $H=\dot H_\sigma^{n/2-1}$, $V=\dot H_\sigma^{n/2}$ and $V'=\dot H_\sigma^{n/2-2}$, with correct low-frequency conventions. Let $e=u/\|u\|_H$ at nonzero $u$, $J(u)v=-\nu Av-B(u,v)-B(v,u)$ and $\rho=(2\operatorname{Re}\langle J(u)e,e\rangle_H)_+$, using zero rate at $u=0$.

For restart $s$ put $A_s(t)=\int_s^t\rho(r)\,dr$, $q_s(t)=e^{-A_s(t)}$.

$$
\boxed{q_s(t)+\int_s^t q_s(r)\rho(r)\,dr=1}
$$

The positive trace-class-valued measure $d\Pi_s=q_s\rho\,|e\rangle\langle e|\,dt$ (zero projector at $u=0$) has terminal trace

$$
\boxed{\operatorname{Tr}\Pi_s([s,T_*))=1
\quad\Longleftrightarrow\quad A_s(T_*^-)=+\infty.}
$$

```mermaid
flowchart LR
    R["Intrinsic positive rate ρ"] --> A["Accumulated action A_s"]
    A --> Q["Remaining mass q_s = exp(−A_s)"]
    A --> M["Accumulated trace mass 1 − q_s"]
    Q --- U["Total mass = 1"]
    M --- U
```

Under the required native critical continuation estimates and forcing integrability, an actual finite singular endpoint forces infinite action. The trace identity alone does not produce a singular solution. Prefix perturbations leave the restarted tail measure invariant when the restart is after the perturbation.

**Distinct closed regular-core unity boundary.** Use the forced Stokes reference $U$ and the cutoff correction $w$. The source defines the normalized budget $D(0)/r^2$, with $\theta(\|w\|_H^2)=1$ inside the core. Under its critical energy and modified-flow continuation hypotheses,

$$
\boxed{\frac{D(0)}{r^2}\le1
\quad\Longrightarrow\quad D(t)\le r^2
\quad\Longrightarrow\quad
\text{exact forced NSE readout}.}
$$

Equality at one is included in this sufficient admission criterion. This budget is **not** the terminal mass-one law, nor an exact universal forced-regularity threshold. The [forced register](endpoints/FORCED_FRONTIER.txt) retains the full energy identities, budget definition, source scopes and open formalization obligations.

---

## III. Optional arithmetic threshold bridge

### M11 — FK critical threshold

**PC_D_Q_CRITICAL_THRESHOLD_LINK**

For the finite wired random-cluster model, integer $d\ge2$, $q\ge1$, let $Z_R$ be the partition sum, $C_R$ the origin-to-boundary connectivity sum and $\theta_R=C_R/Z_R$. With $v=p/(1-p)$, the finite unit root satisfies

$$
\boxed{(R+1)\theta_R(p_R)=1
\quad\Longleftrightarrow\quad
(R+1)C_R=Z_R.}
$$

Under the stated FK sharpness, monotonicity and supercritical connectivity hypotheses, $p_R\to p_c(d,q)$. The link to GGH is a comparison of normalized positive-sum/Gram balance structures. No PDE–FK equivalence, shared dimension identification or closed universal numerical formula is asserted.

---

## Formalization and Netcup evidence

**Latest retained supporting work pass:** [46620944769](https://github.com/randogelist/attack-on-stokes/actions/runs/46620944769), exact source [bf74ecb…](https://github.com/randogelist/attack-on-stokes/tree/bf74ecb0636edbbbac47e8626a85629649b7c3ab).

| Compiled modules | Individually audited endpoints | Additional compiled declarations |
| :---: | :---: | :---: |
| **15** | **44** | **26** |

The 26 additional declarations were compiled but not separately designated for theorem-level axiom audit. They are not 26 further audited endpoints. The recorded result is **NETCUP_WORK_PASS**, not production certification, native PDE coverage, unconditional GGH or a retirement authorization. No new public Main or DU/EH subedge has been individually audited by these receipts.

### Supporting spine and evidence chronology

| Netcup run / receipt | Exact tested source | Scope |
| --- | --- | --- |
| [46600150224](evidence/netcup/46600150224.json) | [910c506…](https://github.com/randogelist/attack-on-stokes/tree/910c5063e4754b3b7eeb2ca7093cd9ad40fd6327) | 13 modules; 31 designated audits; conditional spine |
| [46603265952](evidence/netcup/46603265952.json) | [bb6d99b…](https://github.com/randogelist/attack-on-stokes/tree/bb6d99b915ffdac787f5f8a8fad8a8e7f1cb3791) | 15 modules; 44 designated audits; abstract representation and retraction, including GGH_INJECTIVITY_IFF_CLOSURE (no axiom dependencies) |
| [46604876333](evidence/netcup/46604876333.json) | [0828341…](https://github.com/randogelist/attack-on-stokes/tree/0828341ed4f743f20d8f1aa45308a203eb13e738) | 44 audits; 6 extra compiled inverse-stability, density and topology declarations |
| [46606225197](evidence/netcup/46606225197.json) | [5e649ca…](https://github.com/randogelist/attack-on-stokes/tree/5e649cac572b1bcceb8283f5014ef50253b5a395) | 44 audits; 15 cumulative extras, including 9 finite causal cell inverse declarations |
| [46618951252](evidence/netcup/46618951252.json) | [5287a72…](https://github.com/randogelist/attack-on-stokes/tree/5287a726f615b4f0b42bfabe63a116936ed5b26b) | 44 audits; 21 cumulative extras, including 6 orthogonal causal cut declarations; 12 reused and 3 rebuilt modules |
| [46620944769](evidence/netcup/46620944769.json) | [bf74ecb…](https://github.com/randogelist/attack-on-stokes/tree/bf74ecb0636edbbbac47e8626a85629649b7c3ab) | 44 audits; 26 cumulative extras, including 5 finite spectral Stokes energy and mode-construction declarations |

All receipts remain scoped to their exact historical sources. The public indexing and this presentation do not promote evidence.

### Construction order

```mermaid
flowchart TD
    N["WR05C · Native Stokes completion and trace"]
    N --> H["M4 · Native Hilbert realization"]
    H --> S["M3 · Exact regularity readout"]
    S --> R["M1 · Surjective representation"]
    R --> F["M2 · Readout fidelity"]
    F --> L["M5 · Local Fréchet–Lie"]
    L --> D["M6 · Compatible density + frontier measure"]
    D -.-> B["DU / EH · Shared theorem support"]
    B -.-> O["AB63 / AB64 · Global coverage route"]
```

Current open native obligations include Fourier/Bochner completion, Stokes trace realization, native Sobolev product and causal-cut calibration, smooth chart compatibility and all-horizon assembly. The principal coverage estimate AB63 remains open; AB64 is its conditional no-escape theorem. AB11 and other indexed routes remain alternatives.

### Source organization

| Record | Purpose |
| --- | --- |
| [PROJECT_GOAL.txt](PROJECT_GOAL.txt) | Frozen macro goal and representation scope |
| [GGH_ENDPOINT.txt](GGH_ENDPOINT.txt) · [GGH.lean](GGH.lean) | Original safe-Sobolev native root and Candidate 1 |
| [MAIN_FRONTIER.txt](endpoints/MAIN_FRONTIER.txt) · [MAIN_FRONTIER.json](endpoints/MAIN_FRONTIER.json) | Public M1–M11 architecture, DU/EH support and index migration |
| [FORCED_FRONTIER.txt](endpoints/FORCED_FRONTIER.txt) | M9–M11 statements, examples and source qualifications |
| [EDGE_REGISTER.txt](endpoints/EDGE_REGISTER.txt) · [BRIDGE_REGISTER.txt](endpoints/BRIDGE_REGISTER.txt) | Original M/P/E endpoints and bridge register |
| [CRITICAL_ADMISSION.txt](endpoints/CRITICAL_ADMISSION.txt) | Strict response, closed heat budget and layered admission |
| [RegularRepresentation.lean](Spine/M07/RegularRepresentation.lean) · [RegularRetraction.lean](Spine/M09/RegularRetraction.lean) | Abstract R01–R03 representation and R08–R13 retraction infrastructure |
| [NATIVE_REFERENCE_CALIBRATION.txt](endpoints/NATIVE_REFERENCE_CALIBRATION.txt) | Finite causal cell, orthogonal cut and Stokes calibration |
| [ALL_DIMENSIONAL_CLOSURE_PLAN.txt](endpoints/ALL_DIMENSIONAL_CLOSURE_PLAN.txt) | Seven closure packages, AB01–AB19 |
| [DIFFERENTIAL_CLOSURE.txt](endpoints/DIFFERENTIAL_CLOSURE.txt) · [DIFFERENTIAL_CLOSURE_ENDPOINTS.json](endpoints/DIFFERENTIAL_CLOSURE_ENDPOINTS.json) | AB20–AB64, preferred differential closure architecture |
| [Spine](Spine/README.md) · [State](endpoints/STATE.json) | Conditional source dependencies and evidence status |
| [Netcup setup](ci/netcup/README.md) · [lean-toolchain](lean-toolchain) | Authorized execution and closure-gated retirement |

The frozen implementation M01–M07, AB01–AB64 and R/E/P indices are distinct from the public presentation order and remain unchanged. The original safe-Sobolev GGH root and finite-Gram Candidate 1 remain supporting infrastructure, not established native universal regularity.

Lean 4.33.0 and the pinned Mathlib foundation are retained on Netcup for authorized work tests. No provider pin has been adopted; production registration is unarmed. Local Lean/Lake/kernel execution and GitHub CI compilation are forbidden. No new proof execution, evidence promotion or theorem-binary certification is implied by this README.
