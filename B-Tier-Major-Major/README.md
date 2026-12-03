# MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS

**Frozen goal · B-Tier · Open**  
[All-dimensions assembly plan](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/ASSEMBLY_PLAN.md) · [Seven endpoints](#seven-endpoint-spine) · [Parallel work](#parallel-work) · [21 paper nodes](#paper-nodes) · [Dependency graph](../endpoints/MAJOR_MAJOR_SPINE.json) · [3D register](../endpoints/STRONG_MEASUREMAN_THEOREMS.md)

For every integer $d\ge2$, both $\Omega\in\{\mathbb T^d,\mathbb R^d\}$ and every $\nu>0$, the target is

$$
A_\infty\subseteq\mathrm{Reg}_\infty,\qquad \mu_{d,\Omega}(A_\infty)=1.
$$

Here $A_\infty$ is the original-trace image of the selected globally admitted GGH witnesses. Prescribe one centered full-support Gaussian per dimension and domain, fixed across viscosities, windows and budgets. The exceptional set may depend on viscosity. **[T3_STRONG_MEASUREMAN](../endpoints/T3_STRONG_MEASUREMAN_PLAN.md)** is the first specialization.

<a id="lean-prerequisites--7-uncompiled-candidates"></a>

**B-Tier companion — FRONTIERMAN / sectioned GGH / Heisenberg–Ehrenfest:** [Common analytic architecture](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/FRONTIERMAN_GGH_EH_SECTIONED_ARCHITECTURE_B_TIER.txt). Supplies candidate E1 window sections, E4 eventual-escape actions, and a stopped-flux test for E2 coverage. The prescribed-law mass estimate and selected global native realization remain open. No frozen statement or Lean evidence is changed.

**B-Tier dimensional supply:** [Unconditional dimensional lifts](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/UNCONDITIONAL_DIMENSIONAL_LIFTS_B_TIER.txt). Derives the common all-dimensional maximal-front, cutoff-action, Fourierman, sectioned-GGH, Gaussian-law and Ehrenfest theorem stack without assuming cross-domain or cross-dimension solvability. Universal regularity and fixed-law coverage remain explicitly open.

## Seven-endpoint spine

E0–E6 expose the seven conditional Lean endpoints in `StrongMeasureman.AllDimensions`. Each work index links the endpoint declaration to the paper tasks for its physical application. Two-digit numbers identify paper tasks. A task can be scheduled earlier than the endpoint it supports.

| Endpoint work index | Declaration in dependencies | Direct brick imports | Primary paper tasks |
|---|---|---|---|
| [**E0** · Shared objects](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E0_Objects/README.md) | [`full_of_null_gap`](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMObjects.lean) | — | [00](stage_0/node_00_common_objects.txt) · [01](stage_1/node_01_fixed_gaussian.txt) · [03](stage_1/node_03_exact_sound_readout.txt) |
| [**E1** · Finite sections](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E1_Sections/README.md) | [`finiteTraces_exhaust`](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMSections.lean) | — | [04](stage_1/node_04_finite_chart_sections.txt) · [05](stage_1/node_05_horizon_restriction.txt) |
| [**E2** · Mass of all windows](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E2_WindowMass/README.md) | [`window_mass`](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMWindowMass.lean) | E0 + E1 | [06](stage_2/node_06_selected_global_realization.txt) · [07](stage_2/node_07_almost_sure_realization.txt) · [08](stage_2/node_08_finite_chart_mass.txt) |
| [**E3** · Window route](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E3_WindowRoute/README.md) | [`frontier_of_windows`](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMWindowRoute.lean) | E2 | [09](stage_3/node_09_window_assembly.txt) |
| [**E4** · Action route](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E4_ActionRoute/README.md) | [`frontier_of_actions`](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMActionRoute.lean) | E0 | [12](stage_1/node_12_physical_cutoff_criterion.txt) · [13](stage_2/node_13_fixed_law_action_estimate.txt) · [14](stage_3/node_14_global_regular_trace_lift.txt) · [15](stage_4/node_15_physical_assembly.txt) |
| [**E5** · Conditional assembly](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E5_Frontier/README.md) | [`MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes`](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMFrontier.lean) | E3 + E4 | [16](stage_5/node_16_frontier.txt) |
| [**E6** · Consequence](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E6_Exceptions/README.md) | [`sparse_exceptions`](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/MMExceptions.lean) | E0 | [17](stage_6/node_17_sparse_exceptions.txt) |

**Single entry point.** [Main.lean](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/Main.lean) imports one public module from each of the seven endpoint folders in [MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/). Each endpoint imports one implementation from [dependencies/](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/dependencies/). The original stage modules forward to the new endpoints. Each declaration has a single definition.

**Implementation imports.** E1 uses the native least-cost proof and the set-valued window interface. [Finite trace core](../MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E1_Sections/FiniteTraceCore.lean) · [Window sets](StrongMeasuremanWindowSets.lean). The E4 implementation imports [StrongMeasuremanFiniteSections](StrongMeasuremanFiniteSections.lean). The E5 implementation imports **both** branches. With the repository root as the module root, use `import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.Main`. The build also resolves the existing modules from `B-Tier-Major-Major` and their Spine and Mathlib dependencies. The old stage imports need access to the new root modules. This layout adds no Lake target.

**Proof requirements.** For each triple $(d,\Omega,\nu)$, E5 needs measurable global admission, soundness and **either** `WindowRoute` **or** `ActionRoute`. The choice may vary with the triple. E6 is a consequence.

## Parallel work

### E0 · Shared objects

[00](stage_0/node_00_common_objects.txt) fixes global witnesses, readout and ordinary unforced regularity. [01](stage_1/node_01_fixed_gaussian.txt) specifies the law on smooth mean-zero solenoidal torus data or solenoidal Schwartz data on the whole space. [03](stage_1/node_03_exact_sound_readout.txt) establishes exact sound readout. Supply measurability of the global trace image in the completed law. The common mass lemma transfers probability one from a set to an event missing only a null part of that set.

### E1 → E2 → E3 · Window route

With finite sections $A_{m,k}\uparrow_k A_m$, trace-preserving restriction and $W=\bigcap_m A_m$,

$$
\mu(W)=\inf_m\sup_k\mu(A_{m,k}),\qquad
\mu(W)=1\ \land\ \mu(W\setminus A_\infty)=0
\ \Longrightarrow\ \mu(A_\infty)=1.
$$

Match the witness cost to the strict chart margin and prove measurable exhaustion and shortening ([04](stage_1/node_04_finite_chart_sections.txt) · [05](stage_1/node_05_horizon_restriction.txt)). Develop coverage [08](stage_2/node_08_finite_chart_mass.txt) in parallel with exact realization [06](stage_2/node_06_selected_global_realization.txt) or almost-sure realization [07](stage_2/node_07_almost_sure_realization.txt). Join at [09](stage_3/node_09_window_assembly.txt). E2 computes window mass. It does not supply coverage. A compatible family still needs a witness in the selected global model.

### E0 → E4 · Action route

Under soundness and measurability,

$$
1-\mu(A_\infty)=\mu(S\setminus\mathrm{Reg}_\infty)+\mu(\mathrm{Reg}_\infty\setminus A_\infty).
$$

Identify measurable cutoff actions, detection of breakdown and eventual escape ([12](stage_1/node_12_physical_cutoff_criterion.txt)). Develop fixed-law tightness [13](stage_2/node_13_fixed_law_action_estimate.txt) in parallel with the regular-trace lift [14](stage_3/node_14_global_regular_trace_lift.txt). Join at [15](stage_4/node_15_physical_assembly.txt). The lift can be direct or use [05](stage_1/node_05_horizon_restriction.txt) · [06](stage_2/node_06_selected_global_realization.txt) · [10](stage_2/node_10_regular_data_on_a_window.txt). A direct lift keeps this branch independent of the window branch. The strict QFB shortcut applies to the periodic 3D case. Other instances need their own action criteria.

### E5 → E6 · Assembly and consequence

[16](stage_5/node_16_frontier.txt) joins the two sufficient routes. The existing `_of_routes` declaration concludes an abstract `FrontierSchema` for probability spaces. To obtain the frozen native theorem, instantiate the data, Gaussian laws, NSE regularity and GGH models and discharge the common and route hypotheses for every triple. [17](stage_6/node_17_sparse_exceptions.txt) then gives two null exceptional sets. Their emptiness remains undecided.

### Companion tasks

[02](stage_1/node_02_stokes_coordinates.txt) · [10](stage_2/node_10_regular_data_on_a_window.txt) · [11](stage_2/node_11_smooth_tangent_lie_fibres.txt) develop Stokes coordinates, window surjectivity and smooth Fréchet–Lie tangent fibres. [18](stage_2/node_18_directed_transfer.txt) studies directed domain transfer. [19](stage_1/node_19_universal_constructive_admission.txt) asks for universal admission. [20](stage_2/node_20_heisenberg–ehrenfest_witness.txt) seeks a physical breakdown witness. Neither terminal conjecture is required by E5. The forced and arithmetic branches retain their existing scope.

## Paper nodes

The original stages and file paths are preserved. In the inputs column, + joins prerequisites and OR separates sufficient routes. A list of prerequisites leaves the node's own proof obligation open. The [repository bridge schedule](../parallel-bridge-workflow/README.md) and [3D theorem register](../endpoints/STRONG_MEASUREMAN_THEOREMS.md) retain their own counts and evidence.

| Stage | Node | Inputs | Proposed status |
|---|---|---|---|
| 0 | [00 · Common objects](stage_0/node_00_common_objects.txt) | None | definition required |
| 1 | [01 · Fixed Gaussian](stage_1/node_01_fixed_gaussian.txt) | 00 | construction |
| 1 | [02 · Stokes coordinates](stage_1/node_02_stokes_coordinates.txt) | 00 | domain realization |
| 1 | [03 · Exact sound readout](stage_1/node_03_exact_sound_readout.txt) | 00 | domain realization |
| 1 | [04 · Finite chart sections](stage_1/node_04_finite_chart_sections.txt) | 00 | conditional identity |
| 1 | [05 · Horizon restriction](stage_1/node_05_horizon_restriction.txt) | 00 | domain realization |
| 1 | [12 · Physical cutoff criterion](stage_1/node_12_physical_cutoff_criterion.txt) | 00 | domain realization |
| 1 | [19 · Universal constructive admission](stage_1/node_19_universal_constructive_admission.txt) | 00 | independent conjecture |
| 2 | [06 · Selected global realization](stage_2/node_06_selected_global_realization.txt) | (00 + 05) | open structural input |
| 2 | [07 · Almost-sure realization](stage_2/node_07_almost_sure_realization.txt) | (01 + 04 + 05) | open alternative |
| 2 | [08 · Finite chart mass](stage_2/node_08_finite_chart_mass.txt) | (01 + 04) | open probability input |
| 2 | [10 · Regular data on a window](stage_2/node_10_regular_data_on_a_window.txt) | (02 + 03) | stronger structural input |
| 2 | [11 · Smooth tangent Lie fibres](stage_2/node_11_smooth_tangent_lie_fibres.txt) | (02 + 03) | companion theorem |
| 2 | [13 · Fixed-law action estimate](stage_2/node_13_fixed_law_action_estimate.txt) | (01 + 12) | open probability input |
| 2 | [18 · Directed transfer](stage_2/node_18_directed_transfer.txt) | (01 + 12) | optional open route |
| 2 | [20 · Heisenberg–Ehrenfest witness](stage_2/node_20_heisenberg–ehrenfest_witness.txt) | (00 + 12) | independent obstruction |
| 3 | [09 · Window assembly](stage_3/node_09_window_assembly.txt) | (03 + 04 + 05 + 06 + 08) OR (03 + 04 + 05 + 07 + 08) | conditional deduction |
| 3 | [14 · Global regular-trace lift](stage_3/node_14_global_regular_trace_lift.txt) | (01 + 03) OR (01 + 03 + 05 + 06 + 10) | open lift input |
| 4 | [15 · Physical assembly](stage_4/node_15_physical_assembly.txt) | (03 + 12 + 13 + 14) | conditional deduction |
| 5 | [16 · Frontier](stage_5/node_16_frontier.txt) | 09 OR 15 | open goal |
| 6 | [17 · Sparse exceptions](stage_6/node_17_sparse_exceptions.txt) | 16 | conditional consequence |
