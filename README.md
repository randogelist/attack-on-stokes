# Attack on Stokes

<!-- leaner-cache:start -->
**Total Lean cache on Leaner · 272.50 GB** Measured 2026-12-03 14:01 UTC. [Endpoint register and measurement](cache.txt)
<!-- leaner-cache:end -->

**Current work · replacing Mathlib imports with project-native Lean proofs.** [Mathlib import index and nativization meter](MATHLIB_IMPORTS.md)

The [upstream milestone register](LeanCutout/CompilePackets/README.md#compiled-upstream-milestones) lists 23 Lean declarations from QQRH, HVR, AHVRPNT, Ising Criticality and Methboke, with their hypotheses and build instructions.

**GGH — A Hilbert-geometric representation of Navier–Stokes regularity**

The objective is to represent ordinary NSE regularity through a geometric Hilbert space, with smooth readout, local Lie structure and compatible density. The common representation theorem is independent of the two alternative terminal conjectures.

```math
\LARGE\displaystyle
\boxed{C^\infty_{\sigma,0}
\xrightarrow{\Gamma}
\mathrm{GGH}_{\mathrm{rep}}^\infty
\xrightarrow{\bar\pi}
\mathrm{REGULAR}}
```

**Status:** B-Tier theorem architecture. Native PDE realization remains in progress; neither terminal conjecture has been resolved.

[Project goal](PROJECT_GOAL.txt) · [Unforced statements](docs/UNFORCED.md) · [Forced statements](docs/FORCED.md) · [CI on WSL-Leaner](ci/README.md) · [Formalization and evidence](docs/FORMALIZATION.md) · [Bridge source index](endpoints/BRIDGE_SOURCE_INDEX.md) · [Detailed bridge dossiers](endpoints/BRIDGE_DETAIL_INDEX.md) · [Local Lean endpoints by bridge step](endpoints/SUBSPINE_CUTOUT_ENDPOINTS.md) · [Native source refinements](endpoints/BRIDGE_NATIVE_SOURCE_REFINEMENTS.md) · [Bridge interface and acceptance index](endpoints/BRIDGE_INTERFACE_INDEX.md) · [GGH characterisation](docs/CHARACTERISATION.md)

<a id="checkpoint_major_major"></a>

## Checkpoint_Major_Major · B-Tier

**Frozen frontier goal · [`MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS`](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/)** · Open

The [seven-endpoint spine](B-Tier-Major-Major/README.md#seven-endpoint-spine) maps the [21 paper tasks](B-Tier-Major-Major/README.md#paper-nodes) to uncompiled Lean candidates. [Main.lean](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/Main.lean) imports all seven endpoint modules. E5 accepts either proof route per parameter triple. [Dependency graph](endpoints/MAJOR_MAJOR_SPINE.json)

The goal is sound global GGH admission with probability one on both $\mathbb T^d$ and $\mathbb R^d$ for every $d\ge2$ and $\nu>0$, under one fixed Gaussian law per dimension and domain.

**First target** · `T3_STRONG_MEASUREMAN` · [Theorem register and open dependencies](endpoints/STRONG_MEASUREMAN_THEOREMS.md) · [Project discussion notes](codex-meta/)

[**T3_STRONG_MEASUREMAN_IFF_R3_STRONG_MEASUREMAN**](B-Tier-Major-Major/Strong_measureman.txt) asks whether probability-one global GGH admission on the unit three-torus is equivalent to admission on the whole space at the same viscosity, with one fixed Gaussian law per domain. The derivation gives sufficient conditions for each direction. Fixed-law budget coverage, native admission and the unconditional equivalence remain open. A nonempty null set of physical counterexamples is permitted.

The shared 3D GGH lemma in §9 reduces global admission to countably many trace-preserving horizon tests, conditional on restriction and global realization. The cross-domain probability estimates remain separate.

<a id="checkpoint_major"></a>
<a id="checkpoint_mejor"></a>

## Checkpoint_Major and Checkpoint_Mejor

All eight goals cover every finite $d\ge 2$ on the periodic torus $\mathbb T^d$ and the whole space $\mathbb R^d$, at positive viscosity. Only FDSN uses forcing.

<!-- checkpoint-table:start -->
| Done | Checkpoint | Goal | Registered target | Bridges to close |
| --- | --- | --- | --- | ---: |
| ☐ | Major | Forced FDSN | M9 | 1 |
| ☐ | Major | Unforced GGH | M1–M6 | 0 |
| ☐ | Major | Unforced Ehrenfest obstruction | EH / M8 | 0 |
| ☐ | Major | Unforced constructive conjecture | M7 | 0 |
| ☐ | Mejor | QFB | [D3-QFB](endpoints/subspines/D3-QFB.md) | 1 |
| ☐ | Mejor | Domain equivalence | [D1-TRANSFER](endpoints/subspines/D1-TRANSFER.md) | 1 |
| ☐ | Mejor | Fourierman | `Weak_Fourierman_B` extension | 3 |
| ☐ | Mejor | Measureman | `measureman_B` extension | 1 |
<!-- checkpoint-table:end -->

The D1-TRANSFER checkpoint has a certified 3D reduction. Both cross-domain transfer proofs remain open. [H0108 native pass](https://github.com/randogelist/attack-on-stokes/actions/runs/46923960498)

**Bridges to close** counts distinct bridge targets on that row’s route that still lack an accepted native proof in the tracker. A checked goal (☑) also has evidence for the assembled theorem at its stated scope. The two terminal rows share all 40 bridges. M8 also needs one actual obstruction witness, and M7 needs exact coverage for every datum in every required context.

Fourierman follows the finite Fourier-square budget of the same maximal solution. Its two new domain bridges both use the QFB tail bridge. Measureman has two new domain bridges for a varying full-support Gaussian family under which global regularity and both large-data bounds hold with probability tending to one. In the periodic three-dimensional baseline these bounds are $\lVert a\rVert_2^2>R$ and $\lVert a\rVert_{\dot H^{1/2}}>R$ as $R\to\infty$. These four domain bridges are tracked outside the 69-job schedule. The [Euclidean Measureman theorem](B-Tier-Mejor/MeasuremanEuclideanNativeEvent.lean) covers every finite dimension $d\ge 2$. The torus bridge remains open. [Periodic Fourierman source](LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/WeakFouriermanB.lean#L53) · [Goal contracts and bridge roots](endpoints/MAIN_FRONTIER.json)

The proposed endpoints specify the shared inputs and the domain-specific hypotheses in dimensions $2$, $3$, $4$ and every $d\ge5$. The checklist command also checks that all eight goals cover both domains in each of these four cases. [Dimensional statements and assembly](endpoints/CHECKPOINT_DIMENSIONAL_ENDPOINTS.md) · [Coverage register](endpoints/CHECKPOINT_DIMENSIONAL_ENDPOINTS.json)

Run `python3 parallel-bridge-workflow/checkpoint_table.py --meter` to see the verified count for the 69 public subbridges and the proof recorded for each closure. Each entry counts the named Lean theorem under its registered hypotheses. A downstream theorem can appear while a physical input it requires is still open.

To update the checklist, record the accepted proof in the goal register and run `python3 parallel-bridge-workflow/checkpoint_table.py --write`.

<a id="priority-theorems"></a>

## Priority-Base

The [dimension and domain generalizations](PriorityBase/README.md) give the theorem and hypotheses for each row.

| Local pass | Endpoint | Statement | Lean sources |
|:---:|---|---|---|
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923960498) | NSE_A ↔ NSE_B | At fixed positive viscosity, whole-space and periodic solvability are equivalent exactly when both obstruction transfers hold. Both transfers remain open. | [H0108](LeanCutout/CompilePackets/Historical/HP01/DumpEndpoints/H0108/Check.lean) · [Assembly](PriorityBase/H0108/PriorityBase/H0108.lean) · [Folder](PriorityBase/H0108) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923922833) | $C^\infty_{\sigma,0}$ representation | Encodes smooth, divergence-free, mean-zero data on $\mathbb T^3$ by admissible arithmetic Fourier coefficients and reconstructs the field uniquely. | [PR01](LeanCutout/CompilePackets/PlannedRoots/endpoints/PR01/Check.lean) · [Assembly](PriorityBase/PR01/PriorityBase/PR01.lean) · [Folder](PriorityBase/PR01) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923966996) | QFB | Gives a smooth tail for every periodic 3D Leray–Hopf solution with mean-zero solenoidal energy data. Continuation from zero also requires a matching regular prefix. | [PO07](LeanCutout/CompilePackets/ProjectOwners/endpoints/PO07/Check.lean) · [Assembly](PriorityBase/PO07/PriorityBasePO07.lean) · [Folder](PriorityBase/PO07) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923971398) | $\dot H^{1/2}_{\sigma,0}$ small-data initialisation | On $\mathbb T^3$, if $C_{\mathrm{NL}}\,\lVert a\rVert_{\dot H^{1/2}}<\nu$ with $\nu>0$, one global regular solution starts at $a$, is smooth for positive time and is unique in the Leray–Hopf class. The same datum satisfies AX6. | [PR06](LeanCutout/CompilePackets/PlannedRoots/endpoints/PR06/Check.lean) · [Assembly](PriorityBase/H12Small/PriorityBase/H12Small.lean) · [Folder](PriorityBase/H12Small) |
| [☑](PriorityBase/AHVRPNT/worker-receipt.json) | AHVRPNT unconditional amendment | For the conductor-one principal character, A21 gives reconstruction from continued prime powers and A28 gives convergence of prime-power moments against compactly supported tests. The general A01 statement retains its AHVR hypothesis. | [A21](LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/A21.lean) · [A28](LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/A28.lean) · [Assembly](LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/PriorityBase.lean) · [Folder](PriorityBase/AHVRPNT) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923973315) | `smooth_datum_maximal_classical_front_exists` | For every $\nu>0$, each smooth, divergence-free, mean-zero datum on $\mathbb T^3$ admits a maximal classical velocity and normalized pressure on $[0,T_{\max})$, with $0<T_{\max}\le\infty$. | [Native](LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/WeakFouriermanB.lean#L36) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/MaximalClassicalFront.lean) · [Folder](PriorityBase/MaximalClassicalFront) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923975254) | `exists_safe_h1_restart` | Given a Leray–Hopf path on $\mathbb R^3$ from $a\ne0$ and $S,\nu>0$, some $0<s<S^6\lVert a\rVert_2^4/(2\nu^5)$ has $u(s)\in H^1_\sigma$ and $\lVert u(s)\rVert_2^2\lVert\nabla u(s)\rVert_2^2<\nu^4/S^6$. The same path restarts from its strong right trace at $s$. | [Native](PriorityBase/CanonicalIdentities/Native/QFASafeH1Restart/Endpoint.lean#L87) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/SafeH1Restart.lean) · [Folder](PriorityBase/SafeH1Restart) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923977543) | `sum_norm_physicalH1SigmaSector_sq` | Every $u\in H^1_\sigma(\mathbb R^3)$ satisfies $\sum_{i=0}^5\lVert P_i u\rVert_{H^1}^2=\lVert u\rVert_{H^1}^2$ for the six orthogonal Fourier sector projections. | [Native](LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/PhysicalH1SigmaSectors.lean#L142) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/PhysicalH1SigmaSectors.lean) · [Folder](PriorityBase/PhysicalH1SigmaSectors) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923979652) | `initial_front_eventual_canonical_enstrophy_bound` | For any smooth periodic 3D classical solution on $[0,S)$ at $\nu>0$ and any $0\le T<S$, one constant bounds the enstrophy of all sufficiently large canonical Galerkin truncations from the same datum throughout $[0,T]$. | [Native](LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/EventualEnstrophyBound.lean#L73) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/CanonicalEnstrophy.lean) · [Folder](PriorityBase/CanonicalEnstrophy) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923981985) | `phaseSlice_helicalPower` | For every real Schwartz vector field on $\mathbb R^3$, multiplication of its Fourier transform by $e^{i\lambda\beta(t)\psi(\xi)}$, with $\psi$ smooth, odd and compactly supported, preserves each helical power at every frequency. | [Native](LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/SchwartzPhase.lean#L275) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/HelicalPower.lean) · [Folder](PriorityBase/HelicalPower) |

☑ marks a verified build of the linked native Lean assembly on WSL `Leaner` on E:. A checked box links to the successful run or worker receipt for its source commit. ☐ means a matching pass has yet to be verified.

The five canonical declarations have historical Lean passes. The [combined assembly](PriorityBase/CanonicalIdentities/PriorityIdentities.lean) was submitted to WSL in [Test request `priority-canonical-five-6024b677-r1`](https://github.com/randogelist/test/blob/0647901d4c4ea7be23459499ae3be2130dbefbcf/requests/priority-canonical-five-6024b677-r1.json). [Historical integration audit](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/audits/integration-5a44e985-accepted/endpoint-comparison-map.json) · [Safe restart audit](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/audits/qfa-safe-h1-e6a2ef75-accepted/summary.json)

[Priority-Base statements and hypotheses](endpoints/CONSTRUCTIVE_ENTRYPOINTS.md#priority-base)

## The theorem structure

<p align="center">
  <img src="docs/main-theorem-tree.svg" alt="M1–M6 common unforced theorem tree, parallel open M7 and M8 conjectures, separate forced M9–M10 package and optional M11 threshold link." width="720">
</p>

The six common statements form the unforced representation theorem. M7 and M8 are alternative outcomes, not premises of that theorem. The forced package is separate; M11 is an optional structural link.

---

## I. Unforced — GGH_MAIN

Fix a native context with viscosity $\nu>0$, finite physical horizon $T>0$, dimension $n\ge2$ and domain $\mathbb T^n$ or $\mathbb R^n$. Write $S$ for the smooth solenoidal data core, with zero mean on the torus and the compatible smooth finite-energy core on Euclidean space.

Let $H_c$ be the critical data Hilbert space, $X_T$ the calibrated Stokes trajectory Hilbert space, and $D_T^c\subset H_c$ the ordinary NSE regularity domain through $T$. Then $D_T=D_T^c\cap S$. In the smooth GGH quotient, representatives with the same initial readout are identified.

The following six statements are **the common native theorem targets**. Their analytic calibration is part of the project, not an assumed proof of universal regularity.

### M1 — Surjective representation

Every admitted smooth representative is reachable from smooth solenoidal data.

```math
\LARGE\displaystyle
\boxed{\Gamma_T:S\twoheadrightarrow
\mathrm{GGH}_{\mathrm{rep},T}^{\infty}}
```

The total map may retract nonadmitted inputs to a regular seed. Surjectivity onto the representative quotient is not full exact-datum coverage.

### M2 — Smooth readout fidelity

The readout identifies the smooth representative quotient with the already regular smooth domain.

```math
\LARGE\displaystyle
\boxed{\begin{gathered}
\bar\pi:\mathrm{GGH}_{\mathrm{rep},T}^{\infty}\hookrightarrow S,\\[4pt]
\mathrm{im}\,\bar\pi=D_T
\end{gathered}}
```

```math
\LARGE\displaystyle
\bar\pi(\Gamma_T(a))=a
\quad\Longleftrightarrow\quad a\in D_T
```

Fidelity is exact on admitted data. The raw witness readout need not be injective.

### M3 — Ordinary NSE regularity

The calibrated nonlinear Stokes graph and its response gauge are

```math
\LARGE\displaystyle
\begin{gathered}
F(u)=u-Q(u,u),\\[5pt]
\gamma_T(a;v)=4\beta_v\,
\lVert R_v(Ea-F(v))\rVert_{X_T},\\[8pt]
\boxed{\begin{gathered}
\gamma_T(a;v)<1\\
\Longrightarrow\
\exists u\in X_T:\ F(u)=Ea
\end{gathered}}
\end{gathered}
```

Here $E$ is the heat lift, $Q$ the symmetric Duhamel product, $R_v$ the calibrated response inverse (or the right inverse needed for soundness), and $\beta_v$ its bilinear bound.

With the native trace and solution adapters, the exact graph hit is an ordinary unforced NSE solution with the prescribed initial datum through $T$. Globalization requires compatible finite horizons or an independently certified matching tail.

### M4 — Global Hilbert structure

At fixed $T$, the ambient GGH space is the complete trajectory space in Stokes trace and forcing coordinates.

```math
\LARGE\displaystyle
\boxed{
\mathrm{GGH}_{H,T}=X_T
\underset{\mathrm{isom.}}{\cong}
H_c\oplus Y_T
}
```

Here $Y_T$ is the calibrated forcing-coordinate space. The nonlinear regular solution manifold need not itself be a Hilbert vector space.

### M5 — Local Fréchet–Lie structure

Transport the smooth solenoidal vector-field bracket to the tangent fibre of a regular trajectory through its native solution chart.

```math
\LARGE\displaystyle
\begin{gathered}
[h,k]=(h\cdot\nabla)k-(k\cdot\nabla)h,\\[5pt]
J_a=DU_T(a)=R_{u_a}E,\\[8pt]
\boxed{[J_ah,J_ak]_a=J_a[h,k]}
\end{gathered}
```

The fibre $\mathfrak g_a=J_a(S)$ carries the transported Fréchet Lie algebra and a positive weak Hilbert metric. The claim is local: it does not extend the Lie bracket to the whole critical completion without additional estimates.

### M6 — Smooth–Hilbert density and null frontier

The compatible smooth cores and tangent fibres are dense in their respective Hilbert spaces.

```math
\LARGE\displaystyle
\boxed{\begin{aligned}
\overline{X_T^\infty}^{\,X_T}&=X_T,\\[4pt]
\overline{E(S)}^{\,X_T}&=E(H_c),\\[4pt]
\overline{\mathfrak g_a}^{\,X_T}&=J_a(H_c),\\[4pt]
\overline{D_T^c\cap S}^{\,D_T^c}&=D_T^c
\end{aligned}}
```

Let $F_{\mathrm{acc}}$ be the set of accessible radial interval endpoints. Under admission openness, the independent finite-section measure statement is

```math
\LARGE\displaystyle
\boxed{\mathrm{Leb}_V(V\cap F_{\mathrm{acc}})=0}
\qquad
\begin{gathered}
0<\dim V<\infty,\\
V\subset S\ \text{linear}
\end{gathered}
```

This concerns accessible radial endpoints, not the entire nonadmitted remainder. It does not assert density of regular data in all of $S$.

[Complete common theorem statements and analytic conditions →](docs/UNFORCED.md)

---


## Characterisation of GGH

The critical exact-readout class is defined using the existing GGH representatives with smooth reference centres and arbitrary critical corrections. This is distinct from the smooth quotient and the ambient trajectory Hilbert space.

```math
\LARGE\displaystyle
\begin{gathered}
\mathcal G_{\nu,T}
=\left\{a\in H_c:\exists w\in
\mathrm{GGH}_{\mathrm{rep},T}^{c},\
\pi(w)=a\right\},\\[5pt]
\mathcal G_\nu=\bigcap_{T>0}\mathcal G_{\nu,T}
\end{gathered}
```

### CH01 — Small critical data inside GGH

**GGH_H12_SIGMA_ZERO_SMALL_INCLUSION** · Required construction endpoint · A-Tierable mathematical candidate; native adapters pending.

```math
\LARGE\displaystyle
\boxed{\forall\nu>0:\quad
H^{1/2}_{\sigma,0,\mathrm{small}}(\nu)
\subseteq\mathcal G_\nu}
```

On the unit three-torus the small class uses the exact strict source condition:

```math
\LARGE\displaystyle
H^{1/2}_{\sigma,0,\mathrm{small}}(\nu)
=\left\{a\in\dot H^{1/2}_{\sigma,0}(\mathbb T^3):
C_{\mathrm{NL}}\|a\|_{\dot H^{1/2}}<\nu\right\}
```

The retained SmallH12 source supplies one global ordinary solution with strong critical initial trace, positive-time smoothness, and global critical dissipation and derivative control. The new endpoint must transport that same solution into the native GGH graph and construct exact strict representatives for every finite horizon. No smaller ad hoc radius, initial-time smoothness of rough data, or universal admission is assumed.

[Characterisation and construction dossier](docs/CHARACTERISATION.md) · [Registered CH01 endpoint](endpoints/GGH_CHARACTERISATION.json)

---

## II. The two terminal conjectures

Under native calibration, openness and small-data admission, the constructive–obstructive duality (DU) gives

```math
\LARGE\displaystyle
\boxed{\mathrm{GGH}_C\iff\neg\mathrm{GGH}_O}
```

The two outcomes are complementary. **Both remain open.**

### M7 — GGH_C · Constructive conjecture

Every smooth datum has an exact ordinary NSE GGH representative, for every required context and horizon.

```math
\LARGE\displaystyle
\boxed{\forall a\in S,\quad\bar\pi(\Gamma_T(a))=a}
```

The preferred differential route is the open **AB63 — GGH_PRIME_OSGOOD_CONDITION**:

```math
\LARGE\displaystyle
\frac{
[-\langle\psi_a,[W,\mathcal A_a]\psi_a\rangle]_+
}{
\phi(q_W(a))
}
\le K(a)
```

The estimate requires a fixed divergent Osgood primitive and a majorant $K$ locally bounded on the entire nonzero ambient smooth space, including potential nonadmitted points. AB64 gives conditional no-escape closure if this estimate holds.

### M8 — GGH_O · Ehrenfest obstruction conjecture

An actual accessible radial obstruction exists in at least one required calibrated context.

```math
\LARGE\displaystyle
\boxed{F_{\mathrm{acc}}\ne\varnothing}
```

At any such finite accessible endpoint, the calibrated Ehrenfest obstruction theorem (EH) gives necessary graph-norm escape and divergent oriented flux:

```math
\LARGE\displaystyle
\begin{gathered}
\lVert u\rVert_{X_T}\longrightarrow\infty,
\qquad q_W\longrightarrow0,\\[9pt]
\boxed{\begin{gathered}
\lim_{b\uparrow\tau_\ast}\int_{\tau_0}^{b}
\frac{-\langle\psi,[W,\mathcal A]\psi\rangle}
{\phi(q_W)}\,d\tau\\[3pt]
=+\infty
\end{gathered}}
\end{gathered}
```

Here $\tau$ is the log-amplitude parameter oriented toward the endpoint, not physical time. EH gives a necessary law under native calibration; it does not construct an obstruction. Failure to prove AB63 is not an obstruction witness.

[Duality, Ehrenfest identity and globalization conditions →](docs/UNFORCED.md#the-two-terminal-conjectures)

---

## III. Forced — FDSN

The forced theorem package is independent of the unforced conjectural outcomes. Its graph action changes the force, so forced singularity is not an unforced counterexample.

### M9 — All-dimensional extension

For any finite $n\ge2$, take a smooth solenoidal perturbation $h$ with zero initial trace. Define

```math
\LARGE\displaystyle
\begin{aligned}
u_h&=u+h,\qquad p_h=p,\\[4pt]
f_h&=f+\partial_t h-\nu\Delta h\\
&\quad+(u\cdot\nabla)h+(h\cdot\nabla)u\\
&\quad+(h\cdot\nabla)h .
\end{aligned}
```

For the ordinary pressure-form forced residual $\mathcal N$, this preserves the graph and initial datum exactly:

```math
\LARGE\displaystyle
\boxed{\begin{gathered}
u_h(0)=u(0),\\[4pt]
\mathcal N(u_h,p_h,f_h)=\mathcal N(u,p,f)
\end{gathered}}
```

Concrete manufactured smooth regular witnesses exist on $\mathbb T^n$ and $\mathbb R^n$ in every finite dimension $n\ge2$. The pinned external 3D singular seeds provide the source-dependent periodic and cylindrical suspensions. Pure finite-energy Euclidean singular lifts in $n>3$ remain open (TFRL_n).

### M10 — Analytical critical compensation

Let $\rho$ be the intrinsic positive rate, with accumulated action $A_s(t)=\int_s^t\rho(r)\,dr$ and $q_s(t)=e^{-A_s(t)}$.

**Unit compensation**

```math
\LARGE\displaystyle
\boxed{q_s(t)+\int_s^t q_s(r)\rho(r)\,dr=1}
```

**Terminal trace-one law**

```math
\LARGE\displaystyle
\boxed{\begin{gathered}
\mathrm{Tr}\,\Pi_s([s,T_\ast))=1\\[3pt]
\Longleftrightarrow\quad A_s(T_\ast^-)=+\infty
\end{gathered}}
```

An actual finite singular endpoint requires the native continuation estimates and the source seed; normalization alone is not a singularity witness.

**Separate closed forced regular-core condition**

```math
\LARGE\displaystyle
\boxed{\frac{D(0)}{r^2}\le1}
```

Equality is admitted in this sufficient core-budget condition. It is distinct from the terminal mass-one law and is not a universal exact regularity threshold.

[Concrete forced witnesses, source scope and full energy laws →](docs/FORCED.md)

---

## IV. Optional — arithmetic threshold

### M11 — FK critical threshold link

For the wired finite random-cluster model, the finite unit root satisfies

```math
\LARGE\displaystyle
\boxed{\begin{gathered}
(R+1)\theta_R(p_R)=1\\[3pt]
\Longleftrightarrow\quad (R+1)C_R=Z_R
\end{gathered}}
```

Under the stated sharpness, monotonicity and supercritical connectivity hypotheses, $p_R\to p_c(d,q)$. This is a structural unit-balance comparison, not a PDE–FK equivalence or a dependency of M1–M10.

[Optional threshold statement →](docs/FORCED.md#iii-optional-arithmetic-threshold-bridge)

---

## Constructive input tree

The four principal constructive inputs are **NSE_A ↔ NSE_B**, **arithmetical C∞_σ,0**, **QFB**, and **H12 small critical data**. Their dimensional adapters and native GGH bridges are indexed separately. The new CE01–CE08 edges include a countable arithmetic reference dictionary and strict defect-certificate exhaustion. Universal certificate existence and the missing domain/tail transfers remain open.

[Constructive dependency tree and edge register →](endpoints/CONSTRUCTIVE_ENTRYPOINTS.md)

---

## Original periodic Ehrenfest obstruction

The original physical-time three-dimensional periodic `EHRENFEST_OBSTRUCTION` is recovered at its exact historical source revision. Its stopped-commutator premise implies failure of `NSE_B`; existence of a stopped witness remains open. The physical clock is distinct from the GGH log-amplitude EH branch. A separate index tracks source lanes EP01–EP06 and conditional adapter candidates EP07–EP09.

[Original T³ Ehrenfest source and adapter index →](endpoints/EHRENFEST_T3_PHYSICAL_INDEX.md)

---

## Conjectural closure junction

[Periodic X = REGULAR candidate](PriorityBase/CanonicalIdentities/XRegular.lean) · [B-Tier derivation](PriorityBase/CanonicalIdentities/XRegular/B-Tier.txt) · [Endpoint amendments](endpoints/X_REGULAR_AMENDMENTS.txt)

The opt-in `+XRegular:leanArts` target specializes a general action comparison to the unit three-torus and its strict QFB window. Compilation and the axiom audit are pending. The existing checkpoint evidence is unchanged.

The existing constructive and obstructive conjectures M7/M8 now have a common proposed canonical Galerkin-action junction. CJ-C asks for bounded critical action along a cutoff subsequence at every smooth datum and required horizon; CJ-O asks for one fixed datum and finite horizon with eventual action escape. These are complementary under native calibration, not two additional conjectures. The original physical stopped Ehrenfest premise is a sufficient obstructive provider, not a proved witness.

[Common junction and hypothesized closure edges →](endpoints/CONJECTURAL_CLOSURE_JUNCTION.md)

---

## Native Lean cutout

The cutout has **4,571 imported source files** with static import closure on their respective pinned foundations. Its native packet provides **187 individually selectable declaration checks** plus one aggregate. The register maps the project declarations and eight pinned Mathlib references to their source files and records the source anchors for all 48 bridge targets. Compilation receipts and bridge proof status are tracked separately. [Native packet entry points](LeanCutout/CompilePackets/README.md) · [Declaration and bridge register](LeanCutout/BATCH_74_ENDPOINT_COVERAGE.json) · [Extraction history](LeanCutout/CURRENT_EXTRACTION.md)

---

## Formalization status

PriorityBase endpoint passes are recorded by the native certification workflow and linked in the [Priority-Base table](#priority-base). [Native CI guide](ci/README.md) ? [Historical spine audits](docs/FORMALIZATION.md#historical-netcup-evidence)

**Active native construction:** WR05C — Stokes primitives, Hilbert completion and native trace (M4).

**Principal open coverage estimate:** AB63 — GGH_PRIME_OSGOOD_CONDITION (M7).

The native construction order differs from the public presentation: M4 → M3 → M1 → M2 → M5 → M6. CH01 is an additional required scoped characterisation endpoint, scheduled after its periodic critical adapters. The construction register now has 48 targets (45 nonoptional, 3 optional), including the original 47 subbridges. The separate constructive layer adds eight edge indices CE01–CE08 (four B-Tier derived, four open/partially open); these do not renumber the canonical targets.

[Full construction order, work-pass history and source index →](docs/FORMALIZATION.md)

## Repository map

| Location | Role |
| --- | --- |
| [PROJECT_GOAL.txt](PROJECT_GOAL.txt) | Registered macro goal |
| [endpoints/MAIN_FRONTIER.txt](endpoints/MAIN_FRONTIER.txt) · [JSON](endpoints/MAIN_FRONTIER.json) | Canonical M1–M11 index |
| [endpoints/FORCED_FRONTIER.txt](endpoints/FORCED_FRONTIER.txt) | Canonical forced and optional register |
| [endpoints/STATE.json](endpoints/STATE.json) | Source-bound state and active obligations |
| [endpoints/GGH_CHARACTERISATION.json](endpoints/GGH_CHARACTERISATION.json) | CH01: small critical exact-readout inclusion |
| [B-Tier bridge derivations](endpoints/BRIDGE_IMPORT_DERIVATIONS.md) | Pinned declarations, conditional arguments and remaining native obligations for all 48 construction targets |
| [CI on WSL-Leaner](ci/README.md) | Project runner target on E:, private Actions pool, cache reuse and project integration status |
| [B-Tier bridge subspines](endpoints/subspines/README.md) | 205 local statements with dependencies, arguments and scope for all 69 bridge assignments |
| [Dimensional bridge graph](endpoints/DIMENSIONAL_BRIDGE_GRAPH.md) | Subbridges, source theorem evidence and domain-specific prerequisites beneath the 48 theorem contracts |
| [Parallel bridge workflow](parallel-bridge-workflow/README.md) | Python runner for 69 assignments in 15 stages |
| [endpoints/CONSTRUCTIVE_ENTRYPOINTS.json](endpoints/CONSTRUCTIVE_ENTRYPOINTS.json) | Constructive inputs, dimensional adapters and CE01–CE08 |
| [GGH.lean](GGH.lean) · [GGH_ENDPOINT.txt](GGH_ENDPOINT.txt) | Frozen native root and conditional Candidate 1 |
| [M01–M09 implementation bridges](Spine/bridges/README.md) | B01–B17 theorem targets, source declarations, and remaining native proof obligations |
| [Spine/](Spine/) | Lean implementation and supporting conditional proofs |
| [evidence/](evidence/) · [Netcup archive](ci/archive/netcup/README.md) | Historical GGH spine runs and the retired runner configuration |

The original M1–M11 statements, implementation indices, project goal and source-bound evidence remain unchanged. CH01 is an additive characterisation endpoint in the construction registers. WSL-Leaner on E: is the target for new CI work. No provider pin has been adopted, production registration is unarmed, and native unconditional closure and final certification remain open.
