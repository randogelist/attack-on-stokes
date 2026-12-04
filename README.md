# Attack on Stokes

<a id="checkpoint_major_major"></a>

## MMSM · A-Tierable Frontier

**[MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/)**  
Frozen presentation · Open conjecture · Lean verification pending

The conjecture asks whether **almost every initial datum in the smooth solenoidal space admits a global GGH representative with exactly that trace**. Every admitted datum must generate a global regular solution of the unforced Navier–Stokes equations.

### Statement

For each integer $d\ge2$, take the data space corresponding to the domain.

$$
C=C_{d,\Omega}=
\begin{cases}
C^\infty_{\sigma,0}(\mathbb T^d;\mathbb R^d), & \Omega=\mathbb T^d,\\
\mathcal S_\sigma(\mathbb R^d;\mathbb R^d), & \Omega=\mathbb R^d.
\end{cases}
$$

The torus fields have zero mean. The whole-space fields are Schwartz. Prescribe one centered, full-support Gaussian probability measure $\mu_C$ **on this space $C$**. Keep it fixed across viscosities, horizons and budgets.

Let $C_\nu^{\mathrm{GGH}}$ be the exact initial traces of globally admitted GGH representatives and $\mathrm{Reg}_\nu$ the globally regular data in $C$. For every $\nu>0$, MMSM asserts

$$
\boxed{
\begin{gathered}
C_\nu^{\mathrm{GGH}}\subseteq\mathrm{Reg}_\nu\subseteq C,\\
\mu_C(C_\nu^{\mathrm{GGH}})=\mu_C(C)=1.
\end{gathered}
}
$$

**The measure-one claim is relative to $\mu_C$.** The normalization is $\mu_C(C)=1$. The open coverage claim is $\mu_C(C\setminus C_\nu^{\mathrm{GGH}})=0$. The exceptional set may be nonempty and may depend on $\nu$.

## Proof routes

**First target** · [T3_STRONG_MEASUREMAN](endpoints/T3_STRONG_MEASUREMAN_PLAN.md)  
[Seven endpoints and 21 paper tasks](B-Tier-Major-Major/README.md) · [Dependency graph](endpoints/MAJOR_MAJOR_SPINE.json) · [3D theorem register](endpoints/STRONG_MEASUREMAN_THEOREMS.md)

| Endpoints | Mathematical task |
|---|---|
| E0 · Shared objects | Fix the law, global witnesses, original trace and ordinary regularity domain. |
| E1 → E2 → E3 · GGH windows | Exhaust each window by finite sections, prove full window mass and realize compatible traces globally almost surely. |
| E0 → E4 · Fourier budget | Prove cutoff tightness and lift almost every regular datum to a global witness. |
| E5 · Assembly | Supply measurable, sound admission and either route for each dimension, domain and viscosity. |
| E6 · Exceptions | Deduce that physical breakdown and regular data lacking a GGH representative each have measure zero. |

[Main.lean](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/Main.lean) imports all seven candidates. [E5](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMFrontier.lean) is a conditional reduction. The native NSE/GGH models, prescribed laws and analytical estimates still need to be supplied. The seven candidates remain uncompiled.

## The wider project

[Project goal](PROJECT_GOAL.txt) · [M1–M11 register](endpoints/MAIN_FRONTIER.json) · [Unforced GGH](docs/UNFORCED.md) · [GGH characterisation](docs/CHARACTERISATION.md) · [Forced and arithmetic branches](docs/FORCED.md)

M1–M6 develop representation, Hilbert trajectory coordinates and local Fréchet–Lie geometry. M7 seeks universal admission. M8 seeks a Heisenberg–Ehrenfest breakdown witness. A single witness could coexist with the null exceptional set allowed by MMSM.

<a id="checkpoint_major"></a>
<a id="checkpoint_mejor"></a>

## Checkpoint_Major and Checkpoint_Mejor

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

“Bridges to close” counts outstanding bridge targets on each route. A zero count alone does not certify the checkpoint. [Bridge sources](endpoints/BRIDGE_SOURCE_INDEX.md) · [Parallel workflow](parallel-bridge-workflow/README.md)

<a id="priority-theorems"></a>

## Priority-Base

[Dimension and domain statements](PriorityBase/README.md) · [QNSED · NSE_A ↔ NSE_B, QFB, QFA](PriorityBase/README.md#qnsed) · [Constructive entry points](endpoints/CONSTRUCTIVE_ENTRYPOINTS.md#priority-base)

The four QFA entries are unconditional anchors for QNSED in dimension three. Full physical QFA for every solenoidal L² datum on ℝ³ remains open. [Unconditional QFA anchors](PriorityBase/README.md#unconditional-qfa-anchors)

<details>
<summary>Native endpoint statements and local passes</summary>

| Local pass | Endpoint | Statement | Lean sources |
|:---:|---|---|---|
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923960498) | NSE_A ↔ NSE_B | At fixed positive viscosity, whole-space and periodic solvability are equivalent exactly when both obstruction transfers hold. Both transfers remain open. | [H0108](LeanCutout/CompilePackets/Historical/HP01/DumpEndpoints/H0108/Check.lean) · [Assembly](PriorityBase/H0108/PriorityBase/H0108.lean) · [Folder](PriorityBase/H0108) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923922833) | $C^\infty_{\sigma,0}$ representation | Encodes smooth, divergence-free, mean-zero data on $\mathbb T^3$ by admissible arithmetic Fourier coefficients and reconstructs the field uniquely. | [PR01](LeanCutout/CompilePackets/PlannedRoots/endpoints/PR01/Check.lean) · [Assembly](PriorityBase/PR01/PriorityBase/PR01.lean) · [Folder](PriorityBase/PR01) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923966996) | QFB | Gives a smooth tail for every periodic 3D Leray–Hopf solution with mean-zero solenoidal energy data. Continuation from zero also requires a matching regular prefix. | [PO07](LeanCutout/CompilePackets/ProjectOwners/endpoints/PO07/Check.lean) · [Assembly](PriorityBase/PO07/PriorityBasePO07.lean) · [Folder](PriorityBase/PO07) |
| [☑](PriorityBase/CanonicalIdentities/XRegular/qfa-worker-receipt.json) | QFA · finite horizon | For each ν > 0 and H > 0, a positive ball of solenoidal H¹(ℝ³) data admits mild solutions from the exact datum on [0, H + 1], unique in a common path ball. Each solution extends more than H past the sharp QFA cutoff of its datum. The data radius may depend on ν and H, and the ball contains nonzero data. | [Finite horizon](PriorityBase/CanonicalIdentities/XRegular/QFAFiniteHorizon.lean#L29) · [Nonzero example](PriorityBase/CanonicalIdentities/XRegular/QFAFiniteHorizon.lean#L44) |
| [☑](PriorityBase/CanonicalIdentities/XRegular/qfa-worker-receipt.json) | QFA · exact H¹ data | Every solenoidal H¹(ℝ³) datum at ν > 0 starts a mild solution on a positive interval, unique in its path ball, with the original velocity and weak gradient at time zero. | [H¹ local existence](PriorityBase/CanonicalIdentities/XRegular/QFAH1Window.lean#L46) |
| [☑](PriorityBase/CanonicalIdentities/XRegular/qfa-worker-receipt.json) | QFA · L² approximation | For every solenoidal L²(ℝ³) datum at ν > 0 and every positive tolerance, all sufficiently small positive heat regularizations start nonlinear mild paths that stay within that tolerance of the original datum in L² on a positive interval. Its length may shrink with regularization. | [Energy approximation](PriorityBase/CanonicalIdentities/XRegular/QFAEnergyApproximation.lean#L34) |
| [☑](PriorityBase/CanonicalIdentities/XRegular/qfa-worker-receipt.json) | QFA · transfer from QFB | Every admissible datum on 𝕋³ at ν > 0 admits a periodic weak path for all strict QFB tail times. For every such path, localizing a regular tail slice on any prescribed ball gives a positive mild interval on ℝ³. The local L² error against the periodic representative tends to zero at the start. | [Datum-only transfer](PriorityBase/CanonicalIdentities/XRegular/QFAFromQFB.lean#L27) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923971398) | $\dot H^{1/2}_{\sigma,0}$ small-data initialisation | On $\mathbb T^3$, if $C_{\mathrm{NL}}\,\lVert a\rVert_{\dot H^{1/2}}<\nu$ with $\nu>0$, one global regular solution starts at $a$, is smooth for positive time and is unique in the Leray–Hopf class. The same datum satisfies AX6. | [PR06](LeanCutout/CompilePackets/PlannedRoots/endpoints/PR06/Check.lean) · [Assembly](PriorityBase/H12Small/PriorityBase/H12Small.lean) · [Folder](PriorityBase/H12Small) |
| [☑](PriorityBase/AHVRPNT/worker-receipt.json) | AHVRPNT unconditional amendment | For the conductor-one principal character, A21 gives reconstruction from continued prime powers and A28 gives convergence of prime-power moments against compactly supported tests. The general A01 statement retains its AHVR hypothesis. | [A21](LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/A21.lean) · [A28](LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/A28.lean) · [Assembly](LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/PriorityBase.lean) · [Folder](PriorityBase/AHVRPNT) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923973315) | `smooth_datum_maximal_classical_front_exists` | For every $\nu>0$, each smooth, divergence-free, mean-zero datum on $\mathbb T^3$ admits a maximal classical velocity and normalized pressure on $[0,T_{\max})$, with $0<T_{\max}\le\infty$. | [Native](LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/WeakFouriermanB.lean#L36) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/MaximalClassicalFront.lean) · [Folder](PriorityBase/MaximalClassicalFront) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923975254) | `exists_safe_h1_restart` | Given a Leray–Hopf path on $\mathbb R^3$ from $a\ne0$ and $S,\nu>0$, some $0<s<S^6\lVert a\rVert_2^4/(2\nu^5)$ has $u(s)\in H^1_\sigma$ and $\lVert u(s)\rVert_2^2\lVert\nabla u(s)\rVert_2^2<\nu^4/S^6$. The same path restarts from its strong right trace at $s$. | [Native](PriorityBase/CanonicalIdentities/Native/QFASafeH1Restart/Endpoint.lean#L87) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/SafeH1Restart.lean) · [Folder](PriorityBase/SafeH1Restart) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923977543) | `sum_norm_physicalH1SigmaSector_sq` | Every $u\in H^1_\sigma(\mathbb R^3)$ satisfies $\sum_{i=0}^5\lVert P_i u\rVert_{H^1}^2=\lVert u\rVert_{H^1}^2$ for the six orthogonal Fourier sector projections. | [Native](LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/QuasiFeffermanA/PhysicalH1SigmaSectors.lean#L142) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/PhysicalH1SigmaSectors.lean) · [Folder](PriorityBase/PhysicalH1SigmaSectors) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923979652) | `initial_front_eventual_canonical_enstrophy_bound` | For any smooth periodic 3D classical solution on $[0,S)$ at $\nu>0$ and any $0\le T<S$, one constant bounds the enstrophy of all sufficiently large canonical Galerkin truncations from the same datum throughout $[0,T]$. | [Native](LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/EventualEnstrophyBound.lean#L73) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/CanonicalEnstrophy.lean) · [Folder](PriorityBase/CanonicalEnstrophy) |
| [☑](https://github.com/randogelist/attack-on-stokes/actions/runs/46923981985) | `phaseSlice_helicalPower` | For every real Schwartz vector field on $\mathbb R^3$, multiplication of its Fourier transform by $e^{i\lambda\beta(t)\psi(\xi)}$, with $\psi$ smooth, odd and compactly supported, preserves each helical power at every frequency. | [Native](LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/SchwartzPhase.lean#L275) · [Assembly](PriorityBase/CanonicalIdentities/PriorityIdentities/HelicalPower.lean) · [Folder](PriorityBase/HelicalPower) |

☑ marks a verified build of the linked native Lean assembly on WSL `Leaner` on E:. A checked box links to the successful run or worker receipt for its source commit. ☐ means a matching pass has yet to be verified.

The five canonical declarations have historical Lean passes. The [combined assembly](PriorityBase/CanonicalIdentities/PriorityIdentities.lean) was submitted to WSL in [Test request `priority-canonical-five-6024b677-r1`](https://github.com/randogelist/test/blob/0647901d4c4ea7be23459499ae3be2130dbefbcf/requests/priority-canonical-five-6024b677-r1.json). [Historical integration audit](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/audits/integration-5a44e985-accepted/endpoint-comparison-map.json) · [Safe restart audit](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/audits/qfa-safe-h1-e6a2ef75-accepted/summary.json)

</details>

## Formalization status

<!-- leaner-cache:start -->
**Total Lean cache on Leaner · 294.39 GB** Measured 2026-12-04 10:02 UTC. [Endpoint register and measurement](cache.txt)
<!-- leaner-cache:end -->

[Evidence and scope](docs/FORMALIZATION.md) · [Mathlib import index](MATHLIB_IMPORTS.md) · [Upstream milestones](LeanCutout/CompilePackets/README.md#compiled-upstream-milestones) · [WSL-Leaner workflow](CI_WORKFLOW.md) · [Machine-readable contract](ci/workflow.json) · [Project CI guide](ci/README.md)

## Previous README

[archive_readme](archive_readme) · [Rendered before archiving](https://github.com/randogelist/attack-on-stokes/blob/747f601f473aea0d60e79220b57289c16477730e/README.md)
