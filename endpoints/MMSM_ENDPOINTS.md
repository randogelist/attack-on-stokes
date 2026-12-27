# MMSM endpoint register

**MMSM is conditionally closed under `CX_quantum_exclusion`.** The
[unconditional project goal](../PROJECT_GOAL.txt) remains open.

For every finite dimension $d\ge 2$, both $\Omega=\mathbb T^d$ and
$\Omega=\mathbb R^d$, and each $\nu>0$, let $A_\infty$ denote the
initial traces of the selected global GGH witnesses. The native construction
gives the following set identity before any probability assumption.

$$
A_\infty
= \operatorname{Reg}_\infty
= \bigcap_{n\ge 0}\{a:\mathcal A_{\nu,n}(a)<\infty\}
= \bigcap_{n\ge 0}\{a:\tau_\nu(a)>n+1\}.
$$

Here $\tau_\nu$ is the maximal lifespan. The representation gap is empty.
Under CX the trace set is measurable, dense and has probability one. A
nonempty null exceptional set is allowed. A prescribed countable sequence
of viscosities can share a conull set. The theorem makes no such assertion
for the whole positive real axis.

## All-dimensional theorem

[`MMSMPhysical.LocalNative.Deterministic.PW.equivalence`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/LocalNative/Deterministic/PW/main.lean)
has the following type in its source namespace.

```lean
theorem equivalence (L : Laws) :
    MMSM.MMSM Data (law L) analysis.selected ↔
      CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows)
```

The reverse implication proves MMSM under the matching CX. Each
`L i` is a centered, full-support Borel Gaussian probability fixed by
dimension and domain. The premise and conclusion refer to exactly the same
law. [`WholeThree.coupledLaws`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/WholeThree/Spine/Law.lean)
chooses the two 3D laws below and the native rapid sampler elsewhere.

[`PW.analysis`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/LocalNative/Deterministic/PW/main.lean) constructs `LocalAnalysis` without hypotheses.
[`CXCore`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/CXCore/main.lean) supplies `finite_action`, `trace_eq`,
`action_eq` and `full_measure`. This discharges the deterministic inputs of
the [generic assembly](../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Frontier.lean).

## Remaining estimate for unconditional closure

Proving [`CX_quantum_exclusion`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMQuantumExclusion/MMSMQuantumExclusion/Spine/Action.lean) for this family is equivalent
to proving the following for every case, viscosity and $n\in\mathbb N$.

$$
\mu_{d,\Omega}\{a:\tau_\nu(a)\le n+1\}=0.
$$

Failure at the endpoint counts. The equivalence supplies no independent
estimate of this probability. See the [exclusion register](QUANTUM_EXCLUSION.md).

## Endpoint status

| ID | Boundary | Status for the native construction |
|---|---|---|
| `MMSM-C` | Data, model and law | Constructed on the smooth periodic and solenoidal Schwartz cores. |
| `MMSM-N` | Native soundness | Exact initial readout and representation of every regular datum. |
| `MMSM-W` | Finite windows | CX gives almost-sure survival on every window. The certificate route is optional. |
| `MMSM-A` | Fixed-law action | Finite action is equivalent to strict survival. Zero defect is assumed. |
| `MMSM-QE` | Exclusion bridge | The selected trace and physical regularity sets coincide. |
| `MMSM-F` | All-dimensional frontier | Conditionally closed for all registered cases under the matching CX. |
| `MMSM-X` | Exceptional sets | Physical failure is null under CX. The representation gap is empty even before CX. |

## Retired endpoint aliases

The former seven-stage endpoint hierarchy is no longer live:

| Retired ID | Canonical replacement |
|---|---|
| `E0` | `MMSM-C` |
| `E1`, `E2`, `E3` | `MMSM-W` |
| `E4` | `MMSM-A` |
| `E5` | `MMSM-F` |
| `E6` | `MMSM-X` |

Former paper nodes `00–17` are absorbed by these boundaries. Nodes `18–20`
remain lateral transfer, universal-admission, and obstruction questions.

## Three-dimensional specializations

- [`TorusThree.main`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/TorusThree/main.lean) gives periodic MMSM under `CX_T3`
  for the registered Fourier Gaussian after physical readout.
- [`WholeThree.main`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/WholeThree/main.lean) gives whole-space MMSM under `CX_R3`
  for the image law. The [operator](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/WholeThree/Spine/Operator.lean)
  is continuous and linear with dense range, so the Gaussian retains full support.
- `WholeThree.both_of_quantum_exclusion` specializes the all-case premise
  to both domains. `paired_sample` uses the same random coefficients for
  both solutions and any prescribed sequence of viscosities.

With only `CX_T3`, [`transfer_iff`](https://github.com/randogelist/attack-on-stokes/blob/b041e90a95bb47ff37c0ccd36d716fa009ba51fc/PriorityBase/MMSMPhysical/MMSMPhysical/WholeThree/Spine/Transfer.lean)
leaves one condition for each viscosity. The periodic law must give zero
mass to admitted periodic data whose images fail whole-space admission.
The direct all-case theorem requires no cross-domain regularity transfer.

## Native evidence

| Binding | Recorded value |
|---|---|
| Source | [`b041e90a95bb47ff37c0ccd36d716fa009ba51fc`](https://github.com/randogelist/attack-on-stokes/commit/b041e90a95bb47ff37c0ccd36d716fa009ba51fc) |
| Package and target | `PriorityBase/MMSMPhysical` · `+MMSMPhysical.WholeThree.main:leanArts` |
| Request | [`mmsm-physical-wholethree-e01-20261227-r1-b041e90`](https://github.com/randogelist/test/blob/2792d52d75e47a16007551f41838b64fb59622d4/requests/mmsm-physical-wholethree-e01-20261227-r1-b041e90.json) |
| Worker result | [Leaner 1, run 52133405820, attempt 1](https://github.com/randogelist/test/actions/runs/52133405820/job/161205437044) · FINISHED · build exit 0 · 2026-12-27 |

The checked target imports `TorusThree.main` and the all-case
`LocalNative.Deterministic.PW.main` through its dependencies. The universal
statement comes from `PW.equivalence`. The paired theorem specializes to
dimension three. This work pass applies to that build at the recorded
revision. Final certification, database admission and binary publication
are separate.
